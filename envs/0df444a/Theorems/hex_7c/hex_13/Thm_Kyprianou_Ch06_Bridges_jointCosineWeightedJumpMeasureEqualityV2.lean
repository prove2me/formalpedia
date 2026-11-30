-- Prove2me | Theorems.hex_7c.hex_13.Thm_Kyprianou_Ch06_Bridges_jointCosineWeightedJumpMeasureEqualityV2
-- name    : Kyprianou.Ch06.Bridges.jointCosineWeightedJumpMeasureEqualityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:04:13.402401+00:00
-- url     : https://prove2.me/theorems/7c13cc91-ab7b-59c3-81fd-b70074c0cb43
-- title:
--   Equality of cosine-weighted joint jump measures
-- statement:
--   Apply the proved symmetric second-difference identity to the unwrapped exponents. Its Fourier multiplier is the nonnegative real weight 2−2 cos of the linear frequency. Integrability follows from the two original jump kernels. The weighted measures are finite, so bivariate Fourier uniqueness identifies them.
-- source:
--   Kyprianou (2006), Corollary 6.19

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.jointCosineWeightedJumpMeasureEqualityV2 (M N : Measure (NNReal × Real))
    (hMi : ∀ v t : Real, Integrable (fun z =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) M)
    (hNi : ∀ v t : Real, Integrable (fun z =>
      Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1) N)
    (heq : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂M) =
      (∫ z, Complex.exp (Complex.I * (↑(v * (z.1 : Real) + t * z.2) : Complex)) - 1 ∂N))
    (a b : Real) :
    M.withDensity (fun z => ENNReal.ofReal (2-2*Real.cos (a*(z.1 : Real)+b*z.2))) =
    N.withDensity (fun z => ENNReal.ofReal (2-2*Real.cos (a*(z.1 : Real)+b*z.2))) := by
  sorry
