-- Prove2me | Theorems.hex_80.hex_98.Thm_ElliottHalberstam_card_divisors_le_two_mul_sqrt
-- name    : ElliottHalberstam.card_divisors_le_two_mul_sqrt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:28:24.621191+00:00
-- url     : https://prove2.me/theorems/8098eb14-5dc5-5bae-b0d3-0ca044f19904
-- title:
--   The divisor bound d(n) ≤ 2⌊√n⌋
-- statement:
--   For every natural number $n$, the number of divisors satisfies
--   $$d(n) \le 2 \lfloor \sqrt n \rfloor .$$
--
--   _Role:_ an elementary divisor bound used in the pair-counting estimates for prime powers.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/DivisorBounds.lean#L19-L55

import Mathlib

open Finset

theorem ElliottHalberstam.card_divisors_le_two_mul_sqrt (n : ℕ) : #n.divisors ≤ 2 * Nat.sqrt n := by sorry
