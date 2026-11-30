-- Prove2me | Theorems.hex_a3.hex_dc.Thm_GroundTheory_Automorphic_GL2Classical_infEmb_eq_realEmb
-- name    : GroundTheory.Automorphic.GL2Classical.infEmb_eq_realEmb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:56:56.569595+00:00
-- url     : https://prove2.me/theorems/a3dcce8f-8e66-43bd-a8ac-673fdf2b607b
-- title:
--   GL2 Classical: inf Emb eq real Emb
-- statement:
--   The GL2 Classical construction uses the inf Emb eq real Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L22-L26

import Mathlib
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Manifold ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global

theorem GroundTheory.Automorphic.GL2Classical.infEmb_eq_realEmb (e : archGroup ℚ 2) : infEmb ℚ 2 e = realEmb (archToReal e) := by sorry
