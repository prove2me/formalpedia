-- Prove2me | Theorems.hex_c5.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_gl2ArchRep_gl2Complexify
-- name    : GroundTheory.Automorphic.GL2Classical.gl2ArchRep_gl2Complexify
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:48.08976+00:00
-- url     : https://prove2.me/theorems/c5d71752-e536-5720-91e2-30e44d43189d
-- title:
--   GL2 Classical: gl2 Arch Rep gl2 Complexify
-- statement:
--   The GL2 Classical construction uses the gl2 Arch Rep gl2 Complexify property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L217-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L217-L227

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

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

theorem GroundTheory.Automorphic.GL2Classical.gl2ArchRep_gl2Complexify (u : UEnv ℚ 2) : gl2ArchRep (gl2Complexify u) = uAction u := by sorry
