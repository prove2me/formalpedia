-- Prove2me | Theorems.hex_6a.hex_dc.Thm_Renneson_FormalSteps_layout_of_exclusion
-- name    : Renneson.FormalSteps.layout_of_exclusion
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:58.242916+00:00
-- url     : https://prove2.me/theorems/6adcc8c3-6b26-5e21-8b31-63708b292612
-- title:
--   From validity, $M<2^n$, no four-paths and exclusivity to the full center layout
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. Write $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`) for the domain of a center $c\in\mathbb Z/M\mathbb Z$, $b_0=b$, $b_{k+1}=2b_k-c$, and $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`, arrows followed by another arrow).
--
--   **Hypotheses.** (1) $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. (2) $n\ge2$. (3) $M<2^{n}$. (4) `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). (5) `Exclusive A`: there are no distinct centers $c\neq c'$ with $|D_c|=6$ and either $|D_{c'}|=6$ and $10\le n\le14$, or $|D_{c'}|=5$ and $10\le n\le12$, or $|D_{c'}|=4$ and $n=10$.
--
--   **Conclusion.** `Layout A` holds: hypotheses (1), (2), (4), (5) together with
--   $$\begin{aligned}&|D_c|\le6\ \text{for all }c, &&\text{(SixBound)}\\ &|D_c|=6\ \Rightarrow\ |\mathrm{St}_c|\le2, &&\text{(FewPaths)}\\ &\#\{c:\ b\in D_c,\ |D_c|\ge3\}\le3\ \text{for all }b\in\mathbb Z/M\mathbb Z, &&\text{(Packing, incidence)}\\ &c\ne c',\ |D_c|\ge4,\ |D_{c'}|\ge3\ \Rightarrow\ D_c\cap D_{c'}=\emptyset. &&\text{(Packing, separation)}\end{aligned}$$
--
--   Role: this packages the center lemma (Lemma 5.1: at most six arrows, at most two two-edge paths at six) and the domain lemma (Lemma 6.1) into one structure. In the formal proof of the injective case, assuming that neither basic form holds gives `NoFour`; if `Exclusive` also held, this theorem yields `Layout A`, whose consequences `Layout.profile_bounds` and `Layout.tails` feed the exact certificates of Section 9.6 for $6\le n\le99$. The resulting contradiction shows that two simultaneous centers must exist, which Lemma 6.2 excludes.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.layout_of_exclusion` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Layout.lean#L31-L34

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

variable [NeZero M] {d : ZMod M}

theorem layout_of_exclusion (board : Board A) (size : 2 ≤ A.card)
    (short : M < 2^A.card) (noFour : NoFour A) (exclusive : Exclusive A) : Layout A := by sorry
end
end FormalSteps

end Renneson
