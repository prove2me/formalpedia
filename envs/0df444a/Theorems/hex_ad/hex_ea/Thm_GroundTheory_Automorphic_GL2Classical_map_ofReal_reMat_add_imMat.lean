-- Prove2me | Theorems.hex_ad.hex_ea.Thm_GroundTheory_Automorphic_GL2Classical_map_ofReal_reMat_add_imMat
-- name    : GroundTheory.Automorphic.GL2Classical.map_ofReal_reMat_add_imMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:00:17.430163+00:00
-- url     : https://prove2.me/theorems/adeab841-8ce5-5bcc-8d1c-8ae667887ff4
-- title:
--   GL2 Classical: map of Real re Mat add im Mat
-- statement:
--   The GL2 Classical construction uses the map of Real re Mat add im Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L131-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L131-L136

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

theorem GroundTheory.Automorphic.GL2Classical.map_ofReal_reMat_add_imMat (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (reMat B).map (↑) + Complex.I • (imMat B).map (↑) = B := by sorry
