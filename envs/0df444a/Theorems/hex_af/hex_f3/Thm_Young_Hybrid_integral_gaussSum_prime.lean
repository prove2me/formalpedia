-- Prove2me | Theorems.hex_af.hex_f3.Thm_Young_Hybrid_integral_gaussSum_prime
-- name    : Young.Hybrid.integral_gaussSum_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.829922+00:00
-- url     : https://prove2.me/theorems/aff384cb-0502-5dd5-bbcb-5d17e2073abd
-- title:
--   Mean square of a Gaussian-smoothed sum, expanded
-- statement:
--   The $x$-side, expanded.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L121-L152

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem Young.Hybrid.integral_gaussSum_prime {a : ℝ} (ha : 0 < a) :
    ((∫ x : ℝ, ‖gaussSum' s d lam a x‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        ((Real.sqrt (Real.pi / (2 * a)) : ℂ) * cexp (-((a * (lam m - lam n) ^ 2 / 2 : ℝ) : ℂ))) := by sorry
