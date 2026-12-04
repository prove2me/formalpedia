-- Prove2me | Theorems.hex_9e.hex_91.Thm_cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
-- name    : cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:46:22.711574+00:00
-- url     : https://prove2.me/theorems/9e91bb61-0f1d-5eac-9487-c58dbd9d793e
-- title:
--   cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
-- statement:
--   Automatically extracted helper theorem cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1 from oversized parent candidate 540bc4941e505cbaf96bc9d8b9230221a769d47430a05e68e830dfaf331317f2.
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

theorem cappedNegativeLevyJumpsGiveBoundedUpwardJumpsOfReflectionV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hTrip : IsLevyKhintchineTriplet P X b sigma2 nu)
    (K : ℝ) (hCap : nu (Iio (-K)) = 0) :
    ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → ∀ l : ℝ,
      Tendsto (fun r => -X r w) (nhdsWithin t (Iio t)) (𝓝 l) → -X t w ≤ l+4*(max 1 K) := by sorry
