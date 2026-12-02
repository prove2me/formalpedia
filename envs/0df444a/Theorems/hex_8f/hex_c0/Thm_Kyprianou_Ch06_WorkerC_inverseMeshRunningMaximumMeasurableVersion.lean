-- Prove2me | Theorems.hex_8f.hex_c0.Thm_Kyprianou_Ch06_WorkerC_inverseMeshRunningMaximumMeasurableVersion
-- name    : Kyprianou.Ch06.WorkerC.inverseMeshRunningMaximumMeasurableVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:00:37.860163+00:00
-- url     : https://prove2.me/theorems/8fc03f2e-e2f1-54ae-973e-a82813e581e0
-- title:
--   Measurable right-continuous running-maximum path version
-- statement:
--   For a real Levy process with the stated almost-sure right-continuity and left-limit path regularity, there is a jointly measurable version of its running maximum that agrees with the canonical running maximum at every time on one full-measure set and whose paths are right-continuous.
-- source:
--   Source-faithful auxiliary obligation of Kyprianou.Ch06.WorkerC.inverseMeshShiftedTripleRegeneration (676f809b-3f1f-55b3-b55b-30ffadd427ec). It supplies the measurable running-maximum version needed to pass from raw contact approximations to measurable shifted path triples. Extracted without proof changes from candidates/work_on/Kyprianou_Ch06_inverseMeshShiftedTripleRegeneration_20261201.lean (SHA-256 b7a8caf7e5550864a712cf50002692b7af7514d75efc20d030e77ca96389a7f7). Corrected authoring version adds the source module defining runningMaximum, after terminal publication diagnostic 2fec19b8-6a9c-435d-a6c4-7be5e68ee2fc identified that missing import.

import Mathlib
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.inverseMeshRunningMaximumMeasurableVersion {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ M : Ω → NNReal → ℝ, Measurable M ∧
      ∀ᵐ w ∂P, M w = (fun t => runningMaximum X t w) ∧
        ∀ t, ContinuousWithinAt (fun s => runningMaximum X s w) (Ici t) t := by
  sorry
