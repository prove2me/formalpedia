-- Prove2me | Theorems.hex_5c.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleVanish_proof_4327f33cfa3b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_AmpleVanish_proof_4327f33cfa3b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T22:05:52.20963+00:00
-- url     : https://prove2.me/theorems/5c68e514-8979-57cb-a24f-d40b8bbef22f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Ample Vanish proof 4327f33cfa3b: P2 M Ground Theory Heights  Heights Kleiman Ample Vanish proof 4327f33cfa3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Ample Vanish proof 4327f33cfa3b construction uses the P2 M Ground Theory Heights  Heights Kleiman Ample Vanish proof 4327f33cfa3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PAmpleVanish.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PAmpleVanish.lean#L61-L73

import Mathlib
import Definitions.hex_b5.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsSnapper
import Definitions.hex_64.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsTildeVanish
import Definitions.hex_7c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleCechSt
import Definitions.hex_25.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_AmpleVanish_proof_4327f33cfa3b (hC : VeryAmpleCech.Statement.{u, v, w}) (hE : Extension.Statement.{u, v, w})
    (hT : TildeVanish.Statement.{u, v, w}) : AmpleVanish.Statement.{u, v, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«AmpleVanish».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_AmpleVanish_proof_4327f33cfa3b
