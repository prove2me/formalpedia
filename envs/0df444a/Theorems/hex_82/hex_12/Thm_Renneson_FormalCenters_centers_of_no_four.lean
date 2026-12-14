-- Prove2me | Theorems.hex_82.hex_12.Thm_Renneson_FormalCenters_centers_of_no_four
-- name    : Renneson.FormalCenters.centers_of_no_four
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.56134+00:00
-- url     : https://prove2.me/theorems/8212c1c5-b7ec-53c1-ba57-a002ed1d587b
-- title:
--   Lemma 5.1: at most six arrows per center, at most two two-arrow paths at six
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$. For a *center* $c\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and let $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`) be its *domain*: the inputs of the arrows $b\to 2b-c$ joining two elements of $A$, so that $|D_c|$ is the number of arrows at $c$. Assume:
--
--   1. $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   2. $M<2^n$.
--   3. (`NoFour A`) no center has four consecutive distinct labels: there are no $c,b$ such that $b,\ s_c(b),\ s_c^2(b),\ s_c^3(b)$ all lie in $A$ and are pairwise distinct. (Formally: whenever $b,\ s_c(b),\ s_c^2(b)\in D_c$, which says exactly that the four elements lie in $A$, they are not pairwise distinct.)
--
--   **Conclusion** (`SixBound A` and `FewPaths A`).
--   $$\forall c\in\mathbb{Z}/M\mathbb{Z}:\qquad |D_c|\le6\qquad\text{and}\qquad |D_c|=6\ \Longrightarrow\ \bigl|\{b\in D_c:\ s_c(b)\in D_c\}\bigr|\le2 .$$
--   The set in the second part (`starts A c`) consists of the inputs $b$ that begin a path of two arrows $b\to s_c(b)\to s_c^2(b)$. At a center with at least six arrows there is no cycle and no path of three arrows (`short_at_six`), so this set has one element per two-arrow path; the statement is the paper's description of a six-arrow center as $p\le2$ two-edge paths and $6-2p$ isolated arrows.
--
--   No size condition on $n$ is assumed. The proof applies the assembly theorem `centers`, discharging its cost hypotheses at every translate $A-c$ (Lemma 4.1 and the estimates of Section 5.3).
--
--   Role: this is the center lemma (Lemma 5.1), used throughout Sections 6–9 under the standing assumption that $A$ is not a basic form (so that `NoFour` holds by Lemma 3.1). In the formal main classification its second part is the path hypothesis of the two-center contradiction (Lemma 6.2, `two_centers`), and the six-arrow bound underlies the counting of steps at centers in Section 7.4.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCenters.centers_of_no_four` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCenters/Result.lean#L28-L30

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

namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

theorem centers_of_no_four (board : Board A) (short : M < 2^A.card) (noFour : NoFour A) :
    SixBound A ∧ FewPaths A := by sorry
end
end FormalCenters

end Renneson
