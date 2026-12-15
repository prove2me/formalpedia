-- Prove2me | Theorems.hex_56.hex_04.Thm_Young_Hybrid_card_divisors_le_rpow
-- name    : Young.Hybrid.card_divisors_le_rpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:58.036953+00:00
-- url     : https://prove2.me/theorems/56045cfd-d532-533e-9b42-ca8bf4d9dfa3
-- title:
--   The divisor bound tau(n) << n^eps
-- statement:
--   **The divisor bound** $\tau (n) \ll _\varepsilon  n^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Divisor`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Divisor.lean#L69-L113

import Mathlib

open Finset Real

theorem Young.Hybrid.card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → (#n.divisors : ℝ) ≤ C * (n : ℝ) ^ ε := by sorry
