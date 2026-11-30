-- Prove2me | Theorems.hex_a7.hex_0b.Thm_NullConeGravity_mixed_one_loop_trace_variation
-- name    : NullConeGravity.mixed_one_loop_trace_variation
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:43:07.482151+00:00
-- url     : https://prove2.me/theorems/a70b124b-36ba-530d-b9ac-01bc43bdde87
-- title:
--   Mixed one-loop trace variation in Chandrasekaran Eq. (D.9)
-- statement:
--   For a differentiable family K invertible at the working point, differentiate the first trace variation and log-measure variation. The result includes the linear mixed Hessian term, the ordered inverse variation term, and the mixed log-measure derivative.
-- source:
--   https://arxiv.org/html/2611.34924v1#A4.E9

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

theorem NullConeGravity.mixed_one_loop_trace_variation {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]
    (trace : R →L[ℝ] ℂ) (K dSourceK : ℝ → R) (dLogMeasure : ℝ → ℂ)
    (x hbar : ℝ) (u : Rˣ) (hu : K x = (u : R))
    (dK ddK : R) (ddLogMeasure : ℂ)
    (hK : HasDerivAt K dK x) (hSource : HasDerivAt dSourceK ddK x)
    (hMeasure : HasDerivAt dLogMeasure ddLogMeasure x) :
    let inverse : R := (↑(u⁻¹) : R)
    let factor : ℂ := Complex.I * (hbar : ℂ)
    HasDerivAt
      (fun t => (factor / 2) * trace (Ring.inverse (K t) * dSourceK t) -
        factor * dLogMeasure t)
      ((factor / 2) * trace (inverse * ddK - inverse * dK * inverse * dSourceK x) -
        factor * ddLogMeasure) x := by
  sorry
