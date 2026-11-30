-- Prove2me | Theorems.hex_58.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_HW_torepSig_of_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.HW.torepSig_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:56:34.137808+00:00
-- url     : https://prove2.me/theorems/58981df9-d02d-48f0-a701-1cc4e521b98c
-- title:
--   HW: torep Sig of mem
-- statement:
--   The HW construction uses the torep Sig of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/HighestWeights/ContinuousTorepK.lean#L50-L53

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

theorem ReciprocityTheory.ChartRestriction.DS.HW.torepSig_of_mem {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ Kset ε) : torepSig T g = T.op (torepK ε hg) := by sorry
