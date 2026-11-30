-- Prove2me | Theorems.hex_db.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_of_abs_sub_le_aa239cf9c0d3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_of_abs_sub_le_aa239cf9c0d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:36.039704+00:00
-- url     : https://prove2.me/theorems/db373616-f592-5df4-95be-b12a5c8aad6f
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit log le of abs sub le aa239cf9c0d3: P2 M Ground Theory Heights  Heights Analytic Limit log le of abs sub le aa239cf9c0d3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit log le of abs sub le aa239cf9c0d3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit log le of abs sub le aa239cf9c0d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailShift.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailShift.lean#L11-L25

import Mathlib
import Definitions.hex_e6.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailShift
import Definitions.hex_8a.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOnTargetOfMIntegrable
import Definitions.hex_0c.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot mInt MIntegrable locDens)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_of_abs_sub_le_aa239cf9c0d3 {B a b : ℝ} (hb : Real.exp 1 ≤ b) (ha : 0 < a) (hab : |a - b| ≤ B) :
    Real.log a ≤ (1 + max B 0) * Real.log b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«log_le_of_abs_sub_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_log_le_of_abs_sub_le_aa239cf9c0d3
