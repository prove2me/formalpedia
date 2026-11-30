-- Prove2me | Theorems.hex_9b.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_sup_stable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_sup_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:58.247271+00:00
-- url     : https://prove2.me/theorems/9be3d5bd-2593-5763-8bfb-768a647758be
-- title:
--   Lem K: vc sup stable
-- statement:
--   The Lem K construction uses the vc sup stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L214-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L214-L225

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_sup_stable {G : Set U} {F : Submodule ℂ U} (X : Module.End ℂ U)
    (hG : ∀ w ∈ G, X w ∈ Submodule.span ℂ G ⊔ F) (hF : ∀ x ∈ F, X x ∈ F) :
    ∀ x ∈ Submodule.span ℂ G ⊔ F, X x ∈ Submodule.span ℂ G ⊔ F := by sorry
