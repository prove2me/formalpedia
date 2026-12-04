-- Prove2me | Theorems.hex_b8.hex_2e.Thm_GroundTheory_Automorphic_GL2Classical_exists_eq_finiteDiagonal_mul_pos
-- name    : GroundTheory.Automorphic.GL2Classical.exists_eq_finiteDiagonal_mul_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:36:13.657473+00:00
-- url     : https://prove2.me/theorems/b82e21a0-7499-5821-ad09-060cb1c1ca35
-- title:
--   GL2 Classical: exists eq finite Diagonal mul pos
-- statement:
--   The GL2 Classical construction uses the exists eq finite Diagonal mul pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslates.lean#L43-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslates.lean#L43-L59

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Definitions.hex_66.hex_ce.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspFormsFiniteDim
import Definitions.hex_58.hex_30.Def_GroundTheory_AutomorphicForms_GL2Classical_UnitaryEigenSpan
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex Filter
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm Real InnerProductSpace Manifold NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.exists_eq_finiteDiagonal_mul_pos (g : FiniteAdelicGL ℚ 2) :
    ∃ ξ : GL (Fin 2) ℚ, ∃ u ∈ Gamma0Level N, 0 < (ξ.det.val : ℚ) ∧ g = finiteDiagonal ℚ 2 ξ * u := by sorry
