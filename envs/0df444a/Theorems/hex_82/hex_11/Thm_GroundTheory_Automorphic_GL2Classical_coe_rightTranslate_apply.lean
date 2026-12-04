-- Prove2me | Theorems.hex_82.hex_11.Thm_GroundTheory_Automorphic_GL2Classical_coe_rightTranslate_apply
-- name    : GroundTheory.Automorphic.GL2Classical.coe_rightTranslate_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:50:53.214215+00:00
-- url     : https://prove2.me/theorems/82111d43-c7e0-58b2-8d4d-60f99c5eab3c
-- title:
--   GL2 Classical: coe right Translate apply
-- statement:
--   The GL2 Classical construction uses the coe right Translate apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L52-L54

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter MeasureTheory
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm CuspidalSpectrum
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.coe_rightTranslate_apply (y : AdelicGL ℚ 2) (ψ : AdelicGL ℚ 2 → ℂ) (x : AdelicGL ℚ 2) :
    Automorphic.rightTranslate y ψ x = ψ (x * y) := by sorry
