-- Prove2me | Theorems.hex_85.hex_ad.Thm_irregularAdmissibleClockAscendingHeightSlopeZeroV1
-- name    : irregularAdmissibleClockAscendingHeightSlopeZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:46:28.611266+00:00
-- url     : https://prove2.me/theorems/85ad7ab0-4b06-5462-993a-fa2dcdf114ce
-- title:
--   The irregular marked maximum clock has zero ascending height drift
-- statement:
--   For an admissible local-time clock when the closed upper half-line is irregular, the real ascending-height exponent on the positive Laplace ray has slope zero at infinity.
-- source:
--   Kyprianou (2006), Chapter 7, Lemma 7.10 proof

import Mathlib
import Theorems.hex_a8.hex_6a.Thm_Kyprianou_Ch06_actualKilledHeightComplexLawRealRay
import Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
import Theorems.hex_c5.hex_ee.Thm_Kyprianou_Ch06_WorkerC_measurableInverseEvaluation
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem irregularAdmissibleClockAscendingHeightSlopeZeroV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (L : NNReal → Ω → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hI : IsIrregularFor P X 0 (Ici 0))
    (hκ : ∀ a b : ℂ, 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℂ) else Complex.exp
          (-a * (↑((tau.untopD 0 : NNReal) : ℝ) : ℂ) -
            b * (↑(runningMaximum X (tau.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ) : ℂ) * κ a b)) :
    Tendsto (fun q : ℝ => (κ 0 (q : ℂ)).re / q) atTop (𝓝 0) := by sorry
