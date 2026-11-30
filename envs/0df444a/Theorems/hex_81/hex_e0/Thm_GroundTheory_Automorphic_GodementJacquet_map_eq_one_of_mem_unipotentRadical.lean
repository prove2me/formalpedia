-- Prove2me | Theorems.hex_81.hex_e0.Thm_GroundTheory_Automorphic_GodementJacquet_map_eq_one_of_mem_unipotentRadical
-- name    : GroundTheory.Automorphic.GodementJacquet.map_eq_one_of_mem_unipotentRadical
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:32:48.756126+00:00
-- url     : https://prove2.me/theorems/81e09604-7e4f-5d42-ac04-26294268bf42
-- title:
--   Godement Jacquet: map eq one of mem unipotent Radical
-- statement:
--   The Godement Jacquet construction uses the map eq one of mem unipotent Radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L529-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJLeviZetaBlocks.lean#L529-L540

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.map_eq_one_of_mem_unipotentRadical (θ : levi F n β →* NNReal) (hθ : Continuous θ)
    {γ : Fin n → ℕ} {u : levi F n β} (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n γ) :
    θ u = 1 := by sorry
