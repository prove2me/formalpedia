-- Prove2me | Theorems.hex_97.hex_87.Thm_Renneson_Fonollosa_spectrum
-- name    : Renneson.Fonollosa.spectrum
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T19:30:04.409448+00:00
-- url     : https://prove2.me/theorems/9787b61c-a9f7-5c47-8aa9-3ed413962dcb
-- title:
--   Theorem 1.2: the spectrum of moduli below $2^n$
-- statement:
--   Let $n\ge 2$ and let $M$ be an integer with $0<M<2^n$. A finite set $A\subseteq\mathbb{Z}/M\mathbb{Z}$ with $n=|A|$ elements is *valid* (`Valid`) if for every $m:\mathbb{Z}/M\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sum_{a\in A}a$ one has $m(a)=1$ for all $a\in A$ (here $m(a)\,a$ is the $m(a)$-fold sum); that is, $A$ itself is the only multiset of $n$ elements of $A$ with the sum of $A$.
--
--   **Theorem.** There is a valid set $A\subseteq\mathbb{Z}/M\mathbb{Z}$ with exactly $n$ elements if and only if
--
--   $$M=2^n-2^j\quad\text{for some natural number } j \text{ with } 2^j\le n.$$
--
--   In Lean the right-hand side is `∃ j : ℕ, M + 2^j = 2^n ∧ 2^j ≤ n`, with no natural-number subtraction. The statement covers every $n\ge 2$, including the small sizes $n=2,3,4,5$.
--
--   Consequences. Since $2^j\le n$ means $j\le\lfloor\log_2 n\rfloor$, the least such $M$ is $2^n-2^{\lfloor\log_2 n\rfloor}$ (Theorem 1.1). An odd $M<2^n$ forces $j=0$, so odd moduli carrying a valid $n$-set are at least $2^n-1$; and $M=2^n-2^j$ has $2$-adic valuation exactly $j$.
--
--   Role: Theorem 1.2 of the paper. For $n\ge 6$ it follows from the classification (`Fonollosa.classification`): a valid set below $2^n$ has binary form or is the even exception, and both have moduli of the stated shape; conversely the binary set $\{2^i : 0\le i<n\}$ is valid modulo $2^n-2^j$ whenever $2^j\le n$. The sizes $2\le n\le 5$ come from the finite small-case certificates.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Fonollosa.spectrum` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/Extremizers.lean#L16-L20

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
import Mathlib.Data.Nat.Choose.Central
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
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03

namespace Renneson

namespace Fonollosa
open Finset Research.Modulus
open scoped Classical

variable {M n j : ℕ}

theorem spectrum (hn : 2 ≤ n) (pos : 0 < M) (short : M < 2^n) :
    (∃ A : Finset (ZMod M), A.card = n ∧ Valid A) ↔
      ∃ j : ℕ, M + 2^j = 2^n ∧ 2^j ≤ n := by sorry
end Fonollosa

end Renneson
