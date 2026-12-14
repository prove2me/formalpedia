-- Prove2me | Theorems.hex_55.hex_3b.Thm_Renneson_FormalExchange_nine_of_large
-- name    : Renneson.FormalExchange.nine_of_large
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:56.230416+00:00
-- url     : https://prove2.me/theorems/553b75bc-2059-55a5-9442-627d0d4bffcc
-- title:
--   For $n\ge100$ and $M\le2^n$ some center has at least nine inputs
-- statement:
--   Let $M\ge1$ (`[NeZero M]`) and $G=\mathbb Z/M\mathbb Z$; for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$. Assume
--   $$|A|\ge100\qquad\text{and}\qquad M\le2^{|A|}.$$
--   For $c\in G$ the domain of the center $c$ (`domain A c`) is $D_c=\{x\in A:\ 2x-c\in A\}$ (with `step c x` $=2x-c$), the set of inputs of the arrows $x\to2x-c$ joining two elements of $A$.
--
--   **Theorem.**
--   $$\exists\,c\in G:\qquad |D_c|\ge 9.$$
--
--   The formal proof derives the sharp row estimates (`sharp_of_board`), hence the bound $67/256$ on the proper-exchange mass at every pair without a match and without helpers. If every ordered pair had at most seven helpers, the formal version of Proposition 7.1 would give $R\le67/256$ for the proper-exchange probability $R$, contradicting the strict lower bound $R>67/256$ obtained in Section 8 by averaging over complementary cuts (this uses only validity, $n\ge100$ and $M\le2^n$). Hence some pair $(b,a)$ has at least eight helpers, and the center $2b-a$ then has at least nine inputs.
--
--   Role: this is the formal output of Section 8 (large sizes). In `basic_large` it is combined with the center lemma (Lemma 5.1: when $M<2^n$ and neither basic form occurs, every center has at most six inputs) to prove Theorem 2.1 for all $n\ge100$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.nine_of_large` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Standard.lean#L22-L24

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
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M]

theorem nine_of_large (board : Board A) (hn : 100 ≤ A.card) (hM : M ≤ 2^A.card) :
    ∃ c : ZMod M, 9 ≤ (domain A c).card := by sorry
end
end FormalExchange

end Renneson
