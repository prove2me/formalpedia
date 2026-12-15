-- Prove2me | Theorems.hex_d5.hex_b8.Thm_Young_Hybrid_card_primeBlock_mul_log_ge
-- name    : Young.Hybrid.card_primeBlock_mul_log_ge
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:05.938172+00:00
-- url     : https://prove2.me/theorems/d5b81601-1e75-590f-a618-a5441b7676ca
-- title:
--   Many primes in (P, 8P] not dividing k
-- statement:
--   **Many primes in $(P, 8P]$ not dividing $k$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PrimeBlock`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/PrimeBlock.lean#L96-L122

import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.card_primeBlock_mul_log_ge {P : ℝ} (hP : 2 ^ 20 ≤ P) {k : ℕ} (hk : 1 ≤ k) :
    (P - log k) / 2 ≤ (primeBlock P k).card * log P := by sorry
