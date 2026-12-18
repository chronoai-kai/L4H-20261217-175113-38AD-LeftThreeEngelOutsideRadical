import Target
import Mathlib

private theorem self_inv_of_sq {G : Type*} [Group G] {a : G} (sq : a ^ 2 = 1) :
    a⁻¹ = a :=
  (eq_inv_of_mul_eq_one_right (by simpa [pow_two] using sq)).symm

theorem engel_three_involution_product {G : Type*} [Group G] {a : G}
    (square : a ^ 2 = 1) (engel : ∀ x : G, engelWord x a 3 = 1) (x : G) :
    ((x * a * x⁻¹) * a) ^ 4 = 1 := by
  have inverse := self_inv_of_sq square
  have aa : a * a = 1 := by simpa [pow_two] using square
  let u := x * a * x⁻¹ * a
  have invert : a * u * a = u⁻¹ := by
    dsimp [u]
    rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv, inverse]
    simp only [mul_assoc, aa, mul_one]
  have oneStep : engelWord x⁻¹ a 1 = u := by
    simp [engelWord, inverse, u]
  have twoStep : engelWord x⁻¹ a 2 = u⁻¹ * u⁻¹ := by
    change _⁻¹ * a⁻¹ * _ * a = _
    rw [oneStep, inverse]
    calc
      _ = u⁻¹ * (a * u * a) := by group
      _ = _ := by rw [invert]
  have aux : a * u⁻¹ * a = u := by
    rw [← invert]
    calc
      _ = (a*a) * u * (a*a) := by group
      _ = _ := by simp [aa]
  have flip : a * (u⁻¹ * u⁻¹) * a = u * u := by
    calc
      _ = a * u⁻¹ * (a*a) * u⁻¹ * a := by rw [aa]; group
      _ = (a * u⁻¹ * a) * (a * u⁻¹ * a) := by group
      _ = _ := by rw [aux]
  have threeStep : engelWord x⁻¹ a 3 = u ^ 4 := by
    change _⁻¹ * a⁻¹ * _ * a = _
    rw [twoStep, inverse]
    calc
      _ = (u⁻¹ * u⁻¹)⁻¹ * (a * (u⁻¹ * u⁻¹) * a) := by group
      _ = _ := by rw [flip]; group
  simpa [u, threeStep] using engel x⁻¹

private def additivePowers {G : Type*} [Group G] (r : G) : ℤ →+ Additive G where
  toFun k := Additive.ofMul (r ^ k)
  map_zero' := zpow_zero r
  map_add' := zpow_add r

private def dihedralRotationValue {G : Type*} [Group G] (r : G) (h : r ^ 4 = 1) : ZMod 4 →+ Additive G :=
  ZMod.lift 4 ⟨additivePowers r, by
    change r ^ ((4 : ℕ) : ℤ) = 1
    simpa only [zpow_natCast] using h⟩

private theorem rotation_cast {G : Type*} [Group G] (r : G) (h : r ^ 4 = 1) (k : ℤ) :
    (dihedralRotationValue r h (k : ZMod 4)).toMul = r ^ k := by
  simp [dihedralRotationValue, additivePowers]

def dihedralMapOfInvolutions {G : Type*} [Group G] (a b : G)
    (sa : a ^ 2 = 1) (sb : b ^ 2 = 1) (prod : (a*b) ^ 4 = 1) : DihedralGroup 4 →* G := by
  let r := a*b
  let A (i : ZMod 4) := (dihedralRotationValue r prod i).toMul
  have ra (i j : ZMod 4) : A (i+j) = A i * A j := (dihedralRotationValue r prod).map_add i j
  have rz : A 0 = 1 := (dihedralRotationValue r prod).map_zero
  have ai := self_inv_of_sq sa
  have bi := self_inv_of_sq sb
  have aa : a*a = 1 := by simpa [pow_two] using sa
  have conjugates (i : ZMod 4) : a * A i * a = A (-i) := by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    change a * (dihedralRotationValue r prod (k : ZMod 4)).toMul * a =
      (dihedralRotationValue r prod (-↑k)).toMul
    rw [← Int.cast_neg, rotation_cast, rotation_cast, zpow_neg]
    have invert : a * r * a⁻¹ = r⁻¹ := by
      dsimp [r]
      rw [mul_inv_rev, bi, ai]
      rw [← mul_assoc a a, aa, one_mul]
    have eq := map_zpow (MulAut.conj a) r k
    change a * (r ^ k) * a⁻¹ = (a * r * a⁻¹) ^ k at eq
    rw [invert, inv_zpow, ai] at eq
    exact eq
  have swap (i : ZMod 4) : A i * a = a * A (-i) := by
    rw [← conjugates, ← mul_assoc, ← mul_assoc, aa, one_mul]
  let evaluate : DihedralGroup 4 → G
    | .r i => A i
    | .sr i => a * A i
  refine { toFun := evaluate, map_one' := rz, map_mul' := ?_ }
  rintro (i | i) (j | j)
  · exact ra i j
  · change a * A (j-i) = A i * (a * A j)
    rw [← mul_assoc, swap, mul_assoc, ← ra, sub_eq_add_neg, add_comm]
  · change a * A (i+j) = (a * A i) * A j
    rw [ra, mul_assoc]
  · change A (j-i) = (a * A i) * (a * A j)
    rw [← mul_assoc, conjugates, ← ra, sub_eq_add_neg, add_comm]

theorem two_involutions_dihedral_range {G : Type*} [Group G] (a b : G)
    (sa : a ^ 2 = 1) (sb : b ^ 2 = 1) (prod : (a*b) ^ 4 = 1) :
    ∃ f : DihedralGroup 4 →* G, f.range = Subgroup.closure ({a,b} : Set G) := by
  let f := dihedralMapOfInvolutions a b sa sb prod
  let K := Subgroup.closure ({a,b} : Set G)
  have ha : a ∈ K := Subgroup.subset_closure (by simp)
  have hb : b ∈ K := Subgroup.subset_closure (by simp)
  have ar : ∀ i : ZMod 4, (dihedralRotationValue (a*b) prod i).toMul ∈ K := by
    intro i
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    rw [rotation_cast]
    exact K.zpow_mem (K.mul_mem ha hb) k
  refine ⟨f, le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)⟩
  · rintro g ⟨d, rfl⟩
    rcases d with i | i
    · exact ar i
    · exact K.mul_mem ha (ar i)
  · intro g hg
    rcases (show g = a ∨ g = b by simpa using hg) with equal | equal
    · rw [equal]
      refine ⟨.sr 0, ?_⟩
      change a * (dihedralRotationValue (a*b) prod 0).toMul = a
      rw [show (dihedralRotationValue (a*b) prod 0).toMul = 1 from (dihedralRotationValue (a*b) prod).map_zero, mul_one]
    · rw [equal]
      refine ⟨.sr 1, ?_⟩
      change a * (dihedralRotationValue (a*b) prod 1).toMul = b
      have value : (dihedralRotationValue (a*b) prod 1).toMul = a*b := by
        simpa using rotation_cast (a*b) prod 1
      rw [value, ← mul_assoc, ← pow_two, sa, one_mul]

theorem two_left_three_engel_conjugates_card_dvd_eight {G : Type*} [Group G] {a : G}
    (square : a ^ 2 = 1) (engel : ∀ x : G, engelWord x a 3 = 1) (g h : G) :
    let K := Subgroup.closure ({g*a*g⁻¹,h*a*h⁻¹} : Set G)
    Finite K ∧ Nat.card K ∣ 8 := by
  let A := g*a*g⁻¹
  let B := h*a*h⁻¹
  have conjSquare (x : G) : (x*a*x⁻¹) ^ 2 = 1 := by
    change (MulAut.conj x a) ^ 2 = 1
    rw [← map_pow, square, map_one]
  have prod : (A*B) ^ 4 = 1 := by
    have eq : A*B = h * (((h⁻¹*g)*a*(h⁻¹*g)⁻¹)*a) * h⁻¹ := by dsimp [A,B]; group
    rw [eq]
    change (MulAut.conj h _) ^ 4 = 1
    rw [← map_pow, engel_three_involution_product square engel, map_one]
  obtain ⟨f, eq⟩ := two_involutions_dihedral_range A B (conjSquare g) (conjSquare h) prod
  change Finite (Subgroup.closure ({A,B} : Set G)) ∧ Nat.card (Subgroup.closure ({A,B} : Set G)) ∣ 8
  rw [← eq]
  refine ⟨Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective, ?_⟩
  have dvd := Subgroup.card_range_dvd f
  rw [DihedralGroup.nat_card] at dvd
  exact dvd

theorem two_left_three_engel_conjugates_nilpotent {G : Type*} [Group G] {a : G}
    (square : a ^ 2 = 1) (engel : ∀ x : G, engelWord x a 3 = 1) (g h : G) :
    Group.IsNilpotent (Subgroup.closure ({g*a*g⁻¹,h*a*h⁻¹} : Set G)) := by
  obtain ⟨finite, dvd⟩ := two_left_three_engel_conjugates_card_dvd_eight square engel g h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (IsPGroup.of_card_dvd_pow (p := 2) (n := 3) dvd).isNilpotent

example : ∀ x : DihedralGroup 8, engelWord x (DihedralGroup.sr 0) 3 = 1 := by
  decide +kernel

example :
    let a : DihedralGroup 8 := DihedralGroup.sr 0
    let g : DihedralGroup 8 := DihedralGroup.r 1
    (g*a*g⁻¹)*a = DihedralGroup.r 2 ∧
    ((g*a*g⁻¹)*a)^4 = 1 ∧ ((g*a*g⁻¹)*a)^2 ≠ 1 := by
  decide +kernel

#print axioms two_left_three_engel_conjugates_card_dvd_eight
#print axioms two_left_three_engel_conjugates_nilpotent
