-- Prove2me | Theorems.hex_c8.hex_48.Thm_Sublemma_OEIS_oeis_a064414
-- name    : Sublemma.OEIS.oeis_a064414
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:09.378486+00:00
-- url     : https://prove2.me/theorems/c848dcdd-9c57-5c94-a947-99de4c68f3ba
-- title:
--   OEIS A064414: numbers that divide at least one term in every Fibonacci sequence
-- statement:
--   # OEIS A064414: numbers that divide at least one term in every Fibonacci sequence
--
--   Source: https://oeis.org/A064414
--   -- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
--
--   `m` is in the sequence iff for all `a, b > 0` the sequence `G₁ = a, G₂ = b, Gₖ = Gₖ₋₁ + Gₖ₋₂`
--   has some term divisible by `m`. Conjecture (Logan J. Kleinwaks, in the entry): these are exactly
--   the positive `j` with `j² = ∑_{d ∣ j} φ(d) α(d)`, where `α(d)` = A001177(d) is the least `k ≥ 1`
--   with `d ∣ F_k`.
-- source:
--   https://oeis.org/A064414

import Mathlib
import Definitions.hex_1b.hex_b6.Def_Sublemma_Rem_oeis_a064414

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a064414 : ∀ j : ℕ, 0 < j →
    ((∀ a b : ℕ, 0 < a → 0 < b → ∃ k, j ∣ G a b k) ↔
      j ^ 2 = ∑ d ∈ j.divisors, Nat.totient d * alpha d) := by sorry
end Sublemma.OEIS
