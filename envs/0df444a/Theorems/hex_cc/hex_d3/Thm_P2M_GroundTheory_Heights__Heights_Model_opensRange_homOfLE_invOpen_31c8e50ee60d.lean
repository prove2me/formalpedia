-- Prove2me | Theorems.hex_cc.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Model_opensRange_homOfLE_invOpen_31c8e50ee60d
-- name    : P2M_GroundTheory_Heights__Heights_Model_opensRange_homOfLE_invOpen_31c8e50ee60d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:04.077944+00:00
-- url     : https://prove2.me/theorems/ccd3aea7-0723-51ec-8f54-82c300dff32f
-- title:
--   P2 M Ground Theory Heights  Heights Model opens Range hom Of LE inv Open 31c8e50ee60d: P2 M Ground Theory Heights  Heights Model opens Range hom Of LE inv Open 31c8e50ee60d
-- statement:
--   The P2 M Ground Theory Heights  Heights Model opens Range hom Of LE inv Open 31c8e50ee60d construction uses the P2 M Ground Theory Heights  Heights Model opens Range hom Of LE inv Open 31c8e50ee60d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHomNbhd.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHomNbhd.lean#L15-L19

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_be.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsDescendHom
import Definitions.hex_f4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsGenericPullInj
import Definitions.hex_a8.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomSections
import Definitions.hex_85.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHomNbhd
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

theorem P2M_GroundTheory_Heights__Heights_Model_opensRange_homOfLE_invOpen_31c8e50ee60d {X : Scheme.{0}} (f : X ⟶ SpecZ) {a k : ℤ}
    (h : invOpen f k ≤ invOpen f a) :
    (X.homOfLE h).opensRange = invOpen ((invOpen f a).ι ≫ f) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«opensRange_homOfLE_invOpen» := P2M_GroundTheory_Heights__Heights_Model_opensRange_homOfLE_invOpen_31c8e50ee60d
