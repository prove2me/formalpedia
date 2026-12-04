-- Prove2me | Theorems.hex_7f.hex_7f.Thm_GroundTheory_Automorphic_GL2Classical_gl2Complexify_mem_center
-- name    : GroundTheory.Automorphic.GL2Classical.gl2Complexify_mem_center
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:49.567467+00:00
-- url     : https://prove2.me/theorems/7f7f4073-e148-56e5-b6a4-ecdaf0b0f002
-- title:
--   GL2 Classical: gl2 Complexify mem center
-- statement:
--   The GL2 Classical construction uses the gl2 Complexify mem center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L236-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L236-L244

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

theorem GroundTheory.Automorphic.GL2Classical.gl2Complexify_mem_center {z : UEnv ℚ 2} (hz : z ∈ (isExpLieAlgebra ℚ 2).centerU) :
    gl2Complexify z ∈ Subalgebra.center ℂ (HarishChandra.U 2) := by sorry
