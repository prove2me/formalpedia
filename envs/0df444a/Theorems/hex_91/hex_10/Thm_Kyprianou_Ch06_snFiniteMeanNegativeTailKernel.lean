-- Prove2me | Theorems.hex_91.hex_10.Thm_Kyprianou_Ch06_snFiniteMeanNegativeTailKernel
-- name    : Kyprianou.Ch06.snFiniteMeanNegativeTailKernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:47:01.274073+00:00
-- url     : https://prove2.me/theorems/9110f458-9e63-5e2e-95f5-0ce6da6174d7
-- title:
--   Positive-mean spectrally negative triplet has finite negative tails and integrable unit Laplace kernel
-- statement:
--   The finite first moment and Lévy truncated square moment give finite negative tails and integrability of the unit Laplace kernel against the negative tail density.
-- source:
--   Kyprianou (2006), Exercise 6.5, Chapter 3 moment criterion and integrated-tail formula.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Set

namespace Kyprianou.Ch06
theorem snFiniteMeanNegativeTailKernel
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu) :
    (∀ t : ℝ, 0 < t → nu (Iio (-t)) ≠ ⊤) ∧
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) *
      (nu (Iio (-t))).toReal) (Ioi 0) := by
  sorry
end Kyprianou.Ch06
