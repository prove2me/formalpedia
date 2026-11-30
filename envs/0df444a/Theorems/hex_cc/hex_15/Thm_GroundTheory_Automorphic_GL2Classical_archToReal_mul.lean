-- Prove2me | Theorems.hex_cc.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_archToReal_mul
-- name    : GroundTheory.Automorphic.GL2Classical.archToReal_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:54:07.994392+00:00
-- url     : https://prove2.me/theorems/cc15ec67-d420-57dd-ab14-de4c4a17a1fa
-- title:
--   GL2 Classical: arch To Real mul
-- statement:
--   The GL2 Classical construction uses the arch To Real mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Smooth.lean#L19-L20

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

theorem GroundTheory.Automorphic.GL2Classical.archToReal_mul (e e' : archGroup ℚ 2) : archToReal (e * e') = archToReal e * archToReal e' := by sorry
