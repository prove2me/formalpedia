-- Prove2me | Theorems.hex_9e.hex_33.Thm_Young_Hybrid_prod_inv_one_sub_rpow_le
-- name    : Young.Hybrid.prod_inv_one_sub_rpow_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:18.957157+00:00
-- url     : https://prove2.me/theorems/9e33bbf3-4bf8-59d2-956f-b7a441bbc908
-- title:
--   Euler product over primes dividing m is << m^eps
-- statement:
--   $\prod _{p \mid  m} (1 - p^{-\varepsilon })^{-1} \ll _\varepsilon  m^\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SmoothCount`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothCount.lean#L88-L134

import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.prod_inv_one_sub_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, m ≠ 0 →
      ∏ p ∈ m.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ ≤ C * (m : ℝ) ^ ε := by sorry
