-- Prove2me | Theorems.hex_c9.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac
-- name    : P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:09.862643+00:00
-- url     : https://prove2.me/theorems/c93b0061-2efe-5157-9d7d-aab6b9f0be7e
-- title:
--   P2 M Ground Theory Heights  Heights Model pullback Comp Iso rfl 58aa870216ac: P2 M Ground Theory Heights  Heights Model pullback Comp Iso rfl 58aa870216ac
-- statement:
--   The P2 M Ground Theory Heights  Heights Model pullback Comp Iso rfl 58aa870216ac construction uses the P2 M Ground Theory Heights  Heights Model pullback Comp Iso rfl 58aa870216ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L40-L44

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac {T Y Z : Scheme.{0}} (g : T ⟶ Y) (h : Y ⟶ Z) (M : Z.Modules) :
    pullbackCompIso (rfl : g ≫ h = g ≫ h) (Iso.refl ((Scheme.Modules.pullback h).obj M)) =
      ((Scheme.Modules.pullbackComp g h).app M).symm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«pullbackCompIso_rfl» := P2M_GroundTheory_Heights__Heights_Model_pullbackCompIso_rfl_58aa870216ac
