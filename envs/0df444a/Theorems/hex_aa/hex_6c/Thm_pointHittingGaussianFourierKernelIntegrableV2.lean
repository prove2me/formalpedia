-- Prove2me | Theorems.hex_aa.hex_6c.Thm_pointHittingGaussianFourierKernelIntegrableV2
-- name    : pointHittingGaussianFourierKernelIntegrableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:09.728787+00:00
-- url     : https://prove2.me/theorems/aa6c52a6-1a7e-5748-9c52-8ff84803ea99
-- title:
--   pointHittingGaussianFourierKernelIntegrableV2
-- statement:
--   Automatically extracted helper theorem pointHittingGaussianFourierKernelIntegrableV2 from oversized parent candidate df4e24fad872f2d22f12da26996c4e3661177bc3add7bf7ed7ce6e0e99dbb928.
-- source:
--   candidate-decomposition:24086ebb-7a98-47b5-bc44-94ce392b3c51:df4e24fad872f2d22f12da26996c4e3661177bc3add7bf7ed7ce6e0e99dbb928

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set

theorem pointHittingGaussianFourierKernelIntegrableV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    0 < sigma2 → Integrable (fun θ : ℝ => ((1 : ℂ) / (1 + Psi θ)).re) volume := by sorry
