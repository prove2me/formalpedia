-- Prove2me | Theorems.hex_95.hex_ea.Thm_Young_Hybrid_integrable_kernel_expSum
-- name    : Young.Hybrid.integrable_kernel_expSum
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.042045+00:00
-- url     : https://prove2.me/theorems/95ea0163-1e4f-5506-a429-a3b1a0280ebe
-- title:
--   Integrability of a Gaussian-weighted exponential sum
-- statement:
--   For $T>0$, $$t\mapsto e^{-\pi t^2/T^2}\Big|\sum_{n\in s} d_n e^{i t\lambda_n}\Big|^2$$ is Lebesgue integrable on $\mathbb R$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Gaussian`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Gaussian.lean#L178-L209

import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid
variable (s : Finset ℕ) (d : ℕ → ℂ) (lam : ℕ → ℝ)

theorem Young.Hybrid.integrable_kernel_expSum {T : ℝ} (hT : 0 < T) :
    Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / T ^ 2) * t ^ 2) * ‖expSum s d lam t‖ ^ 2) := by sorry
