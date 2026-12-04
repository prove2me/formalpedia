-- Prove2me | Theorems.hex_5a.hex_cd.Thm_GroundTheory_Automorphic_GL2Classical_reMat_map_ofReal
-- name    : GroundTheory.Automorphic.GL2Classical.reMat_map_ofReal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:52.480092+00:00
-- url     : https://prove2.me/theorems/5acd19e4-58d6-5159-85dc-01eb09df4d6e
-- title:
--   GL2 Classical: re Mat map of Real
-- statement:
--   The GL2 Classical construction uses the re Mat map of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Complexify.lean#L125-L126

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

theorem GroundTheory.Automorphic.GL2Classical.reMat_map_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) : reMat (A.map (↑)) = A := by sorry
