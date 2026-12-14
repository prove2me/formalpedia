-- Prove2me | Theorems.hex_94.hex_f3.Thm_Renneson_FormalCenters_no_four_of_nonbasic
-- name    : Renneson.FormalCenters.no_four_of_nonbasic
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:01.092259+00:00
-- url     : https://prove2.me/theorems/94f3536e-639d-5529-934e-9f6b9a299654
-- title:
--   Lemma 3.1: outside the basic forms no center has four consecutive distinct labels
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$. For $c,b\in\mathbb{Z}/M\mathbb{Z}$ put $s_c(b)=2b-c$ (`step c b`) and $D_c=\{b\in A:\ s_c(b)\in A\}$ (`domain A c`). Call $A$ affinely equivalent to $B$ (`AffineEquivalent A B`) if $\{ux+v:\ x\in A\}=B$ for some unit $u$ and some $v$ in $\mathbb{Z}/M\mathbb{Z}$. Assume:
--
--   1. $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   2. $M<2^n$.
--   3. $A$ is not in a basic form (`BasicForms A` fails), where $A$ is in a basic form if either
--      - $M+1=2^n$ and $A$ is affinely equivalent to $\{1,2,4,\dots,2^{n-1}\}\subseteq\mathbb{Z}/M\mathbb{Z}$ (`binaryCoins n M`), or
--      - (`EvenException A`) $n$ is even, $M=2h$ for a natural number $h$ with $h+1=2^{n-1}$, and $A$ is affinely equivalent to $\{h\}\cup\{2,4,\dots,2^{n-1}\}\subseteq\mathbb{Z}/M\mathbb{Z}$ (the set `insert h (evenCycle (n-1) M)`).
--
--   **Conclusion** (`NoFour A`). For all $c,b\in\mathbb{Z}/M\mathbb{Z}$,
--   $$b,\ s_c(b),\ s_c^2(b),\ s_c^3(b)\in A\ \Longrightarrow\ \text{these four elements are not pairwise distinct}.$$
--   (Formally the premise reads $b,\ s_c(b),\ s_c^2(b)\in D_c$, which is equivalent.) Writing $g=b-c$, the four elements are $c+g,\ c+2g,\ c+4g,\ c+8g$, so after translating the center to $0$ the statement forbids four distinct labels $g,2g,4g,8g$ in a valid non-basic set.
--
--   No lower bound on $n$ is assumed.
--
--   Role: this is the second assertion of Lemma 3.1 (four consecutive distinct labels at any center imply a basic form), proved via the classification of four-term doubling paths of Section 3. In the main proof one assumes for contradiction that $A$ is not a basic form; this theorem then supplies `NoFour A`, the standing hypothesis of Section 5 and of the center lemma `centers_of_no_four`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalCenters.no_four_of_nonbasic` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalCenters/Result.lean#L35-L52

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

theorem no_four_of_nonbasic (board : Board A) (short : M < 2^A.card) (miss : ¬ BasicForms A) :
    NoFour A := by sorry
end
end FormalCenters

end Renneson
