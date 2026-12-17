-- Prove2me | Theorems.hex_9c.hex_05.Thm_Young_Hybrid_one_add_norm_pow_mul_norm_fourier_le
-- name    : Young.Hybrid.one_add_norm_pow_mul_norm_fourier_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:44.317408+00:00
-- url     : https://prove2.me/theorems/9c0530f9-5eea-5900-a36e-7a4d35d6c9fb
-- title:
--   Decay of the Fourier transform
-- statement:
--   **Decay of the Fourier transform**: $(1 + \|w\|)^4 \|𝓕f(w)\| \le  136 \sum _{j \le  4} \int  \|D^j f\|$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L61-L100

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.one_add_norm_pow_mul_norm_fourier_le {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) (w : ℂ) :
    (1 + ‖w‖) ^ 4 * ‖𝓕 f w‖ ≤
      136 * ∑ j ∈ Finset.range 5, ∫ v, ‖iteratedFDeriv ℝ j f v‖ := by sorry
