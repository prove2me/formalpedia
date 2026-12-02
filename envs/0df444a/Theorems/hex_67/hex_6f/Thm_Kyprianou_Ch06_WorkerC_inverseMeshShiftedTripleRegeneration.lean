-- Prove2me | Theorems.hex_67.hex_6f.Thm_Kyprianou_Ch06_WorkerC_inverseMeshShiftedTripleRegeneration
-- name    : Kyprianou.Ch06.WorkerC.inverseMeshShiftedTripleRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T12:44:18.707964+00:00
-- url     : https://prove2.me/theorems/676f809b-3f1f-55b3-b55b-30ffadd427ec
-- title:
--   Raw-filtration regeneration of shifted local-time triples at common-clock inverse levels
-- statement:
--   At a finite inverse level of the sum of two continuous maximum local times, provided maximum-contact occupation is positive immediately afterward, the shifted path and local-time triple has the original law independently of every event in the stopped information. The corresponding measurable path versions satisfy the stopped law identity needed for common inverse-level mesh rewards.
-- source:
--   Source-faithful auxiliary obligation for Kyprianou.Ch06.WorkerC.irregularNegativeOccupationProportionality (74de01b7-67df-5565-b6a6-47d7cc215ce5). It isolates the raw-filtration inverse-level regeneration step required by the accepted M6 common-clock mesh strategy. Exact local draft: candidates/work_on/Kyprianou_Ch06_inverseMeshShiftedTripleRegeneration_20261201.lean (SHA-256 b7a8caf7e5550864a712cf50002692b7af7514d75efc20d030e77ca96389a7f7); the parent obtains the positive-tail hypothesis from Proved WorkerC3.commonClockInversePositiveOccupationTail (b8897152-b755-5436-9b81-5221359adf24).

import Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
import Theorems.hex_c4.hex_16.Thm_Kyprianou_Ch06_WorkerC_rawObservationApproximationOfPositiveContactTail
import Theorems.hex_84.hex_56.Thm_Kyprianou_Ch06_WorkerC3_commonClockInverseStoppedContactVersionWithoutCompleteness
import Theorems.hex_7a.hex_6b.Thm_Kyprianou_Ch06_WorkerC3_eventualFiniteStoppingTimes
import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Bases
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.inverseMeshShiftedTripleRegeneration {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure NNReal) [SFinite μ] [NullSingletonClass μ]
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ)
    (L A : NNReal → Ω → NNReal) (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (hA : IsContinuousLocalTimeAtMaximum P F X A) (r : NNReal)
    (hTail : ∀ᵐ w ∂P, ∀ a : NNReal,
      inverseLocalTime (fun t v => L t v + A t v) r w < (a : WithTop NNReal) →
      0 < μ (MaximumContactTimes X w ∩
        Ioo ((inverseLocalTime (fun t v => L t v + A t v) r w).untopD 0) a)) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.1
    ∃ (T : Ω → WithTop NNReal) (V Z : Ω → NNReal → ℝ × ℝ × NNReal),
      IsStopTime G T ∧ (∀ᵐ w ∂P, T w = inverseLocalTime (fun t v => L t v + A t v) r w) ∧
      Measurable V ∧ Measurable Z ∧
      (∀ᵐ w ∂P, T w ≠ ⊤ → V w = ShiftedLocalTimeTriple X L T w) ∧
      (∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w) ∧
      ∀ H : Set Ω, MeasurableSet[InformationAtStop G T] H →
        (∀ B : Set (NNReal → ℝ × ℝ × NNReal), MeasurableSet B →
          P {w | (w ∈ H ∧ T w ≠ ⊤) ∧ ShiftedLocalTimeTriple X L T w ∈ B} =
            P {w | w ∈ H ∧ T w ≠ ⊤} * P {w | OriginalLocalTimeTriple X L w ∈ B}) ∧
        (P.restrict {w | w ∈ H ∧ T w ≠ ⊤}).map V =
          P {w | w ∈ H ∧ T w ≠ ⊤} • P.map Z := by
  sorry
