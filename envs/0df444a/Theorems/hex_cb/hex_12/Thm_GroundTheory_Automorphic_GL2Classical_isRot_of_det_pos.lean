-- Prove2me | Theorems.hex_cb.hex_12.Thm_GroundTheory_Automorphic_GL2Classical_isRot_of_det_pos
-- name    : GroundTheory.Automorphic.GL2Classical.isRot_of_det_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:14:26.488999+00:00
-- url     : https://prove2.me/theorems/cb125951-20ff-5ad1-9f2f-d7ffc7235045
-- title:
--   GL2 Classical: is Rot of det pos
-- statement:
--   The GL2 Classical construction uses the is Rot of det pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L67-L68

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

theorem GroundTheory.Automorphic.GL2Classical.isRot_of_det_pos {x : archCompact ℚ 2} (h : 0 < (kMat x).det.val) : IsRot x := by sorry
