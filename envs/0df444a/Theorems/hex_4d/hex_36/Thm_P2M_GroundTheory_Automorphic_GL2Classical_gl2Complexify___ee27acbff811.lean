-- Prove2me | Theorems.hex_4d.hex_36.Thm_P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
-- name    : P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:38:24.323481+00:00
-- url     : https://prove2.me/theorems/4d3616d7-1990-5d8a-849e-1343fb9a359e
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical gl2 Complexify   ee27acbff811: P2 M Ground Theory Automorphic GL2 Classical gl2 Complexify   ee27acbff811
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical gl2 Complexify   ee27acbff811 construction uses the P2 M Ground Theory Automorphic GL2 Classical gl2 Complexify   ee27acbff811 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L212-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L212-L215

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing

theorem P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811 (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ X) =
      UniversalEnvelopingAlgebra.ι ℂ ((lieRealMat X).map (↑)) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«gl2Complexify_ι» := P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
