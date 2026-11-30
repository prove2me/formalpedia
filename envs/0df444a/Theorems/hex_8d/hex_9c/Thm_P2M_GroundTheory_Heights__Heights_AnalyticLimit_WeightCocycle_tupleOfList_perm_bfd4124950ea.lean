-- Prove2me | Theorems.hex_8d.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:09:38.649666+00:00
-- url     : https://prove2.me/theorems/8d9c87b1-118b-56f6-90d3-2e9f23463b08
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List perm bfd4124950ea: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List perm bfd4124950ea
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List perm bfd4124950ea construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle tuple Of List perm bfd4124950ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L26-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L26-L62

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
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
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea {L L' : List (LocPot X)} (h : L.Perm L') :
    ∀ n, L.length = n → ∃ σ : Equiv.Perm (Fin n), tupleOfList n L' = tupleOfList n L ∘ σ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«tupleOfList_perm» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_tupleOfList_perm_bfd4124950ea
