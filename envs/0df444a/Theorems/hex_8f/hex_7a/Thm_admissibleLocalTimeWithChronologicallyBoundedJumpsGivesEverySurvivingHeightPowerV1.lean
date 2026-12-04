-- Prove2me | Theorems.hex_8f.hex_7a.Thm_admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
-- name    : admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:46:22.591101+00:00
-- url     : https://prove2.me/theorems/8f7ac311-8823-5e2c-9f01-eaaa83ebceac
-- title:
--   admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
-- statement:
--   Automatically extracted helper theorem admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1 from oversized parent candidate 540bc4941e505cbaf96bc9d8b9230221a769d47430a05e68e830dfaf331317f2.
-- source:
--   candidate-decomposition:509b716b-91a4-56fc-8b7c-dccedb6dc2b0:540bc4941e505cbaf96bc9d8b9230221a769d47430a05e68e830dfaf331317f2

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory Classical Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem admissibleLocalTimeWithChronologicallyBoundedJumpsGivesEverySurvivingHeightPowerV1
    {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (X : NNReal → Omega → ℝ)
    (L : NNReal → Omega → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (J : ℝ) (hJ : 0 ≤ J)
    (hJump : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → ∀ z : ℝ,
      Tendsto (fun r => X r w) (nhdsWithin t (Iio t)) (𝓝 z) → X t w ≤ z+J) :
    ∀ r : NNReal, 0 < r → ∀ k : ℕ,
      Integrable (fun w => let tau := inverseLocalTime L r w
        if tau = ⊤ then (0:ℝ) else (runningMaximum X (tau.untopD 0) w)^k) P := by sorry
