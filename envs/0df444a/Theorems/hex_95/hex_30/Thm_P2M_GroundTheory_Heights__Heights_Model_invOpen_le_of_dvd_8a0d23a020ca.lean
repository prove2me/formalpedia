-- Prove2me | Theorems.hex_95.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca
-- name    : P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:14:14.003752+00:00
-- url     : https://prove2.me/theorems/95306c25-cd0c-5d15-bcea-e09ffd51df33
-- title:
--   P2 M Ground Theory Heights  Heights Model inv Open le of dvd 8a0d23a020ca: P2 M Ground Theory Heights  Heights Model inv Open le of dvd 8a0d23a020ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Model inv Open le of dvd 8a0d23a020ca construction uses the P2 M Ground Theory Heights  Heights Model inv Open le of dvd 8a0d23a020ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadHom.lean#L72-L75

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_fd.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInsideRat
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom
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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca {X : Scheme.{0}} (f : X ⟶ SpecZ) {m k : ℤ} (h : m ∣ k) :
    invOpen f k ≤ invOpen f m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«invOpen_le_of_dvd» := P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca
