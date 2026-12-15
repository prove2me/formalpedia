-- Prove2me | Theorems.hex_6d.hex_ed.Thm_Young_Hybrid_integral_kernel_expSum
-- name    : Young.Hybrid.integral_kernel_expSum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.745696+00:00
-- url     : https://prove2.me/theorems/6ded3f2a-87f3-5ad8-b15c-b9f53d18cb45
-- title:
--   Gaussian-weighted mean square of an exponential sum, expanded
-- statement:
--   The $t$-side, expanded.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L89-L119

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem Young.Hybrid.integral_kernel_expSum {T : ℝ} (hT : 0 < T) :
    ((∫ t : ℝ, Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, d m * (starRingEnd ℂ) (d n) *
        (T * cexp (-((T ^ 2 * (lam m - lam n) ^ 2 / (4 * Real.pi) : ℝ) : ℂ))) := by sorry
