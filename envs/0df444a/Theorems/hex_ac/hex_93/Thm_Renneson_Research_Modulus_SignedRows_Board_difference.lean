-- Prove2me | Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
-- name    : Renneson.Research.Modulus.SignedRows.Board.difference
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:58.22352+00:00
-- url     : https://prove2.me/theorems/ac93810b-9eb4-5bc6-9a2f-dec991d59c00
-- title:
--   Difference uniqueness on a valid set with injective doubling
-- statement:
--   Let $N$ be any natural number (for $N=0$, $\mathbb{Z}/0\mathbb{Z}=\mathbb{Z}$) and let $A\subseteq\mathbb{Z}/N\mathbb{Z}$ be a finite set. Assume $A$ is a *board* (`Board A`), meaning:
--
--   - $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   - doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ implies $x=y$.
--
--   **Theorem.** Let $x,y,u,v\in A$ with $x\ne y$ and $u\ne v$. Then
--
--   $$x-y=u-v\quad\Longrightarrow\quad x=u\ \text{and}\ y=v.$$
--
--   Thus a nonzero difference of two elements of a board determines the ordered pair. In the proof, validity reduces the claim to the swapped case $x=v$, $u=y$; there $x-y=y-x$ gives $x+x=y+y$, which injective doubling excludes.
--
--   Role: Section 2, in the paragraph before Theorem 2.1: when doubling is injective, two-letter sums determine their pair, "hence each nonzero difference determines its ordered pair". This difference uniqueness is used repeatedly: for $m_1\le 1$ in Lemma 4.1 and elsewhere in Section 4, in Lemma 6.2, and in the exchange counts of Section 7.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.Board.difference` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Fixed.lean#L105-L122

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem Board.difference (h : Board A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A)
    (hne : x ≠ y) (hne' : u ≠ v) (eq : x-y = u-v) : x = u ∧ y = v := by sorry
end
end Research.Modulus.SignedRows

end Renneson
