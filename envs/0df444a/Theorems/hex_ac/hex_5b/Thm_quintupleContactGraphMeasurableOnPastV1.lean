-- Prove2me | Theorems.hex_ac.hex_5b.Thm_quintupleContactGraphMeasurableOnPastV1
-- name    : quintupleContactGraphMeasurableOnPastV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:52:26.368821+00:00
-- url     : https://prove2.me/theorems/ac5bf318-ba13-5b88-bdac-fb00c38d572b
-- title:
--   Measurability of a contact graph truncated to the observed past
-- statement:
--   For two progressively measurable real processes, the equality graph truncated at a deterministic time is jointly measurable in calendar time and the filtration at that time.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_e2.hex_a7.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_debut_lt
import Theorems.hex_8c.hex_4d.Thm_Kyprianou_Ch06_WorkerC_runningMaximumAdaptedRightContinuous
open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem quintupleContactGraphMeasurableOnPastV1
    {Ω : Type} [MeasurableSpace Ω]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (Y M : NNReal → Ω → ℝ)
    (hY : IsStronglyProgressive F Y) (hM : IsStronglyProgressive F M) (t : NNReal) :
    @MeasurableSet (NNReal × Ω) (.prod inferInstance (F t))
      ({q : NNReal × Ω | Y q.1 q.2 = M q.1 q.2} ∩ (Iic t ×ˢ univ)) := by sorry
