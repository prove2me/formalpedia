-- Prove2me | Theorems.hex_a1.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torep_exp_diag
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.torep_exp_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:59:06.12475+00:00
-- url     : https://prove2.me/theorems/a1c8da35-e3e0-43f3-9acd-a1a3d113f27d
-- title:
--   HW: torep exp diag
-- statement:
--   The HW construction uses the torep exp diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L154-L164

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.HW.torep_exp_diag (d : Fin n → ℂ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun a => Complex.exp (d a)) := by sorry
