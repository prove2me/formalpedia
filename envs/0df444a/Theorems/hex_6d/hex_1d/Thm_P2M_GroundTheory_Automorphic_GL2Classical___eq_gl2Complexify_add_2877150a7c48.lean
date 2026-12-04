-- Prove2me | Theorems.hex_6d.hex_1d.Thm_P2M_GroundTheory_Automorphic_GL2Classical___eq_gl2Complexify_add_2877150a7c48
-- name    : P2M_GroundTheory_Automorphic_GL2Classical___eq_gl2Complexify_add_2877150a7c48
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:28.863576+00:00
-- url     : https://prove2.me/theorems/6d1d7f50-2cd9-5775-b950-28d143667124
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical   eq gl2 Complexify add 2877150a7c48: P2 M Ground Theory Automorphic GL2 Classical   eq gl2 Complexify add 2877150a7c48
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical   eq gl2 Complexify add 2877150a7c48 construction uses the P2 M Ground Theory Automorphic GL2 Classical   eq gl2 Complexify add 2877150a7c48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L229-L234

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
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

theorem P2M_GroundTheory_Automorphic_GL2Classical___eq_gl2Complexify_add_2877150a7c48 (B : HarishChandra.gl 2) :
    UniversalEnvelopingAlgebra.ι ℂ B =
      gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ (lieOfRealMat (reMat B))) +
        Complex.I • gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ (lieOfRealMat (imMat B))) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«ι_eq_gl2Complexify_add» := P2M_GroundTheory_Automorphic_GL2Classical___eq_gl2Complexify_add_2877150a7c48
