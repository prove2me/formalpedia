-- Prove2me | Theorems.hex_ae.hex_0c.Thm_GroundTheory_Automorphic_GL2Classical_complexOpGL2_map_ofReal
-- name    : GroundTheory.Automorphic.GL2Classical.complexOpGL2_map_ofReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:01:41.535772+00:00
-- url     : https://prove2.me/theorems/ae0c8c2a-276c-5d2c-af13-f3ac5f2a90a9
-- title:
--   GL2 Classical: complex Op GL2 map of Real
-- statement:
--   The GL2 Classical construction uses the complex Op GL2 map of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L141-L143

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

theorem GroundTheory.Automorphic.GL2Classical.complexOpGL2_map_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) :
    complexOpGL2 (A.map (↑)) = realOpGL2 A := by sorry
