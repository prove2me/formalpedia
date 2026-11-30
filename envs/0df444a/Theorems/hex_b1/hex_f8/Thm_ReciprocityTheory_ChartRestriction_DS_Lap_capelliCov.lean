-- Prove2me | Theorems.hex_b1.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_capelliCov
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.capelliCov
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:25.085917+00:00
-- url     : https://prove2.me/theorems/b1f802c0-63fa-5266-93b6-9acf241445b8
-- title:
--   Lap: capelli Cov
-- statement:
--   The Lap construction uses the capelli Cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L119-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L119-L139

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_6a.hex_cf.Thm_P2M_UpperTheory_Reformulated_B_Qf26_tmA_sm_sum__1a2d79d19c55
import Theorems.hex_0b.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qh27_smooth_on_group_sum__6121d826b00c
import Theorems.hex_bf.hex_f4.Thm_P2M_UpperTheory_Reformulated_B_Qi25_sum__8f7927b3f793

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Matrix ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
universe u

theorem ReciprocityTheory.ChartRestriction.DS.Lap.capelliCov : CapelliCovStatement.{u} := by sorry
