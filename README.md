# A left 3-Engel element outside the Hirsch–Plotkin radical

## Original statement

Does some group $G$ contain a left 3-Engel element $a$ outside its Hirsch–Plotkin radical?

## Source or original work

A. Abdollahi posed Problem 17.11 in the Kourovka Notebook. The catalog entry is from Bespoke Labs. Hadjievangelou and coauthors survey results on left 3-Engel elements.

## Definitions and assumptions

Put $E_0(x,y)=x$ and $E_{n+1}(x,y)=E_n(x,y)^{-1}y^{-1}E_n(x,y)y$. Being left 3-Engel means that $E_3(x,a)=1$ for every $x$ in $G$. The Hirsch–Plotkin radical is the largest normal locally nilpotent subgroup. A group is locally nilpotent if every finite subset generates a nilpotent subgroup.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Kourovka problem 17.11 (main)

https://raw.githubusercontent.com/bespokelabsai/conjecture-bench/8d494791ace5894b860585d67ba8e69dbfed6376/problems/extended-catalog/kourovka-notebook/kourovka-main-17-011.json

File SHA-256: f4de69624e2a4cbe658e264592669636839f97f8f896a4c8104687abf0105a67

ConjectureBench, kourovka-main-17-011, statement.text, lines 1 and 2 before the signature

Is there a group containing a left 3-Engel element which does not belong to
the Hirsch–Plotkin radical?
