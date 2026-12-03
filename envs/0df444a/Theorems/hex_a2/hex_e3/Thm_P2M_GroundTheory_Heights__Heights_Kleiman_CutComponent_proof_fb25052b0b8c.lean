-- Prove2me | Theorems.hex_a2.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutComponent_proof_fb25052b0b8c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CutComponent_proof_fb25052b0b8c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T07:05:56.225338+00:00
-- url     : https://prove2.me/theorems/a2e3e80f-9f5d-550e-b044-525181816162
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cut Component proof fb25052b0b8c: P2 M Ground Theory Heights  Heights Kleiman Cut Component proof fb25052b0b8c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cut Component proof fb25052b0b8c construction uses the P2 M Ground Theory Heights  Heights Kleiman Cut Component proof fb25052b0b8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutComponent.lean#L16-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutComponent.lean#L16-L77

import Mathlib
import Definitions.hex_30.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutComponentSt
import Definitions.hex_e1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutZeroNotLeSt
import Definitions.hex_77.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutNonemptySt
import Definitions.hex_d3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutDimLowerSt
import Definitions.hex_4b.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutComponent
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
attribute [local instance] MvPolynomial.gradedAlgebra
universe u w

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CutComponent_proof_fb25052b0b8c (hZ : CutZeroNotLe.Statement.{u, w}) (hE : CutNonempty.Statement.{u, w})
    (hD : CutDimLower.Statement.{u, w}) : CutComponent.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CutComponent».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_CutComponent_proof_fb25052b0b8c
