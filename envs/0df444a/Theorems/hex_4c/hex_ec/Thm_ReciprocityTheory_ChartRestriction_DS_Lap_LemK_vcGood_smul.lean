-- Prove2me | Theorems.hex_4c.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcGood_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcGood_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:41:25.755132+00:00
-- url     : https://prove2.me/theorems/4cec6e01-93b8-5dba-874d-f8578d926b7a
-- title:
--   Lem K: vc Good smul
-- statement:
--   The Lem K construction uses the vc Good smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L35-L40

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcGood_smul (T : Fin n → Fin n → Module.End ℂ U) (P : (Fin n → ℝ) → Prop) {w : U}
    (hw : w ∈ vcGood T P) (c : ℂ) : c • w ∈ vcGood T P := by sorry
