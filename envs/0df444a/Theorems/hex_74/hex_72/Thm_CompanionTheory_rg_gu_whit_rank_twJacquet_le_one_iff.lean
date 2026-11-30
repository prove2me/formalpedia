-- Prove2me | Theorems.hex_74.hex_72.Thm_CompanionTheory_rg_gu_whit_rank_twJacquet_le_one_iff
-- name    : CompanionTheory.rg.gu.whit.rank_twJacquet_le_one_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:18:39.705789+00:00
-- url     : https://prove2.me/theorems/747280a8-5d98-5636-b065-52e8ffe79996
-- title:
--   whit: rank tw Jacquet le one iff
-- statement:
--   The whit construction uses the rank tw Jacquet le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/RankDual.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/WhittakerModels/RankDual.lean#L23-L44

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_71.hex_e3.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_WhittakerModels_RankDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Module
open CompanionTheory CompanionTheory.rg CompanionTheory.rg.gu CompanionTheory.rg.gu.whit

theorem CompanionTheory.rg.gu.whit.rank_twJacquet_le_one_iff {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (N : Subgroup G) (θ : N →* ℂˣ) :
    Module.rank ℂ (TwJacquet ρ N θ) ≤ 1 ↔
      Module.rank ℂ (GroundTheory.Automorphic.Whittaker.equivariantFunctionals ρ (fun u : N => ((θ u : ℂˣ) : ℂ))) ≤ 1 := by sorry
