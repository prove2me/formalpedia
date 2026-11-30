-- Prove2me | Theorems.hex_9d.hex_10.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:32:00.800148+00:00
-- url     : https://prove2.me/theorems/9d104e4d-5da5-570f-b0a4-995054bcad5a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass summable shell 446ecbbdefce: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass summable shell 446ecbbdefce
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass summable shell 446ecbbdefce construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass summable shell 446ecbbdefce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMass.lean#L16-L23

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce (D : ℕ) : Summable fun k : ℕ => ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«summable_shell» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_summable_shell_446ecbbdefce
