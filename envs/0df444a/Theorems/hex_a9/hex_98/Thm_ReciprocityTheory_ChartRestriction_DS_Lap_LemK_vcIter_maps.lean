-- Prove2me | Theorems.hex_a9.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcIter_maps
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcIter_maps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:42:09.581749+00:00
-- url     : https://prove2.me/theorems/a998427d-369b-5f75-8264-9e3a7a9172b4
-- title:
--   Lem K: vc Iter maps
-- statement:
--   The Lem K construction uses the vc Iter maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L302-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/VermaConeA.lean#L302-L308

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcIter_maps (A : Module.End ℂ U) (θ : ℕ → ℂ) (F : ℕ → Submodule ℂ U)
    (hstep : ∀ k, ∀ x ∈ F k, A x - θ k • x ∈ F (k + 1)) (k0 : ℕ) :
    ∀ i, ∀ x ∈ F k0, vcIter A θ k0 i x ∈ F (k0 + i)
  := by sorry
