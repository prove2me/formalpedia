-- Prove2me | Theorems.hex_8a.hex_0f.Thm_GroundTheory_Automorphic_GL2Classical_IsRefl_mul_isRot
-- name    : GroundTheory.Automorphic.GL2Classical.IsRefl.mul_isRot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:14:35.139485+00:00
-- url     : https://prove2.me/theorems/8a0f8f7d-00a3-5044-9cda-7df5b2de232f
-- title:
--   Is Refl: mul is Rot
-- statement:
--   The Is Refl construction uses the mul is Rot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L73-L76

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.GL2Classical.IsRefl.mul_isRot {x y : archCompact ℚ 2} (hx : IsRot x) (hy : IsRefl y) : IsRefl (x * y) := by sorry
