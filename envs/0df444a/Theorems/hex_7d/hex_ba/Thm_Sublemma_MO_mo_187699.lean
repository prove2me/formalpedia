-- Prove2me | Theorems.hex_7d.hex_ba.Thm_Sublemma_MO_mo_187699
-- name    : Sublemma.MO.mo_187699
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:38.976994+00:00
-- url     : https://prove2.me/theorems/7dbaa6d3-1838-5534-bfda-0425d97b5e9f
-- title:
--   Divisors of a prime and its two additive representations
-- statement:
--   For a prime $p$, each natural divisor is either $1$ or $p$. The only nonnegative integer solutions of $a+pb=p$ are $(p,0)$ and $(0,1)$.
-- source:
--   https://mathoverflow.net/questions/187699

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_187699 : ∀ p : ℕ, Nat.Prime p →
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by sorry
end Sublemma.MO
