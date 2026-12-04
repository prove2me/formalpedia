-- Prove2me | Theorems.hex_62.hex_6d.Thm_pointHittingBoundedVariationZeroDriftPolarV2
-- name    : pointHittingBoundedVariationZeroDriftPolarV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:12.179186+00:00
-- url     : https://prove2.me/theorems/626d317b-f776-57e5-81de-06f50c77348b
-- title:
--   pointHittingBoundedVariationZeroDriftPolarV2
-- statement:
--   Automatically extracted helper theorem pointHittingBoundedVariationZeroDriftPolarV2 from oversized parent candidate df4e24fad872f2d22f12da26996c4e3661177bc3add7bf7ed7ce6e0e99dbb928.
-- source:
--   candidate-decomposition:24086ebb-7a98-47b5-bc44-94ce392b3c51:df4e24fad872f2d22f12da26996c4e3661177bc3add7bf7ed7ce6e0e99dbb928

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set

theorem pointHittingBoundedVariationZeroDriftPolarV2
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
    sigma2 = 0 → ((∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤) → (b - ∫ z : ℝ in {z | |z| < 1}, z ∂Pi) = 0 → ¬ {x : ℝ | 0 < P {w : Omega | ∃ t : NNReal, 0 < t ∧ X t w = x}}.Nonempty := by sorry
