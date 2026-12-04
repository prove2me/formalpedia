-- Prove2me | Theorems.hex_81.hex_bd.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_pow_finRepCusp
-- name    : GroundTheory.Automorphic.GL2Classical.cuspOp_pow_finRepCusp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:15:13.060115+00:00
-- url     : https://prove2.me/theorems/81bd6bce-d76f-5f01-97e4-a1ed175efaea
-- title:
--   GL2 Classical: cusp Op pow fin Rep Cusp
-- statement:
--   The GL2 Classical construction uses the cusp Op pow fin Rep Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L175-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L175-L179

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

theorem GroundTheory.Automorphic.GL2Classical.cuspOp_pow_finRepCusp (B : Matrix (Fin 2) (Fin 2) ℂ) (j : ℕ) (g : FiniteAdelicGL ℚ 2)
    (ψ : cuspForms ℚ 2) : (cuspOp B ^ j) (finRepCusp ℚ 2 g ψ) = finRepCusp ℚ 2 g ((cuspOp B ^ j) ψ) := by sorry
