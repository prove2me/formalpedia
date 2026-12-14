-- Prove2me | Theorems.hex_5e.hex_c2.Thm_Renneson_FormalSteps_middle_structure
-- name    : Renneson.FormalSteps.middle_structure
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:58.023257+00:00
-- url     : https://prove2.me/theorems/5ec2dde2-c288-5dfb-a559-dcc4e1e16857
-- title:
--   At a center of size $\ge4$, middle arrows form a single triangle
-- statement:
--   Let $M$ be any natural number (for $M=0$, $\mathbb Z/0\mathbb Z=\mathbb Z$) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set. Assume that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$.
--
--   For $c\in\mathbb Z/M\mathbb Z$ the domain of the center $c$ is $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`); each $b\in D_c$ is regarded as an arrow (step) $b\to 2b-c$ at $c$, and $|D_c|$ is the size of the center. Put $b_0=b$, $b_{k+1}=2b_k-c$. The arrows followed by another arrow form $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`), and the arrows preceded by another arrow form $\mathrm{En}_c=\{2b-c:\ b\in\mathrm{St}_c\}$ (`ends A c`). Assume also `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). The middle arrows are $\mathrm{Mid}_c=\mathrm{St}_c\cap\mathrm{En}_c$ (`middle A c`, both preceded and followed), the initial arrows are $\mathrm{In}_c=\mathrm{St}_c\setminus\mathrm{En}_c$ (`initial A c`, followed but not preceded), and $\mathrm{Tri}_c=\{b\in D_c:\ b_1\in D_c,\ b_2\in D_c,\ b_3=b,\ b_1\neq b\}$ (`triangles A c`) is the set of arrows at $c$ lying on a cycle of length three.
--
--   **Statement.** Let $c\in\mathbb Z/M\mathbb Z$ with $|D_c|\ge4$ and $\mathrm{Mid}_c\neq\emptyset$. Then
--   $$|\mathrm{Mid}_c|=3,\qquad \mathrm{St}_c=\mathrm{Tri}_c,\qquad |\mathrm{In}_c|=0.$$
--   So the only followed arrows at $c$ are the three arrows of one triangle, and there is no path of two or more arrows at $c$.
--
--   Role: Section 7.4 notes that a triangle (cycle of length three) occurs only at small centers and that at size five the other two arrows are isolated, since a further two-edge path would give a rival after deleting the triangle. This lemma is used for the size-five center at $n=7$ in `Layout.tails` and for the estimate $2T\le3(V_4-B_4)$ of (E9) in `Layout.profile_bounds`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.middle_structure` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Triangle.lean#L58-L64

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

theorem middle_structure (board : Board A) (noFour : NoFour A)
    (size : 4 ≤ (domain A c).card) (some : (middle A c).Nonempty) :
    (middle A c).card = 3 ∧ starts A c = triangles A c ∧ (initial A c).card = 0 := by sorry
end
end FormalSteps

end Renneson
