-- Prove2me | Theorems.hex_cb.hex_bf.Thm_GroundTheory_Automorphic_GL2Classical_translateSpanCusp_le_smoothVectors
-- name    : GroundTheory.Automorphic.GL2Classical.translateSpanCusp_le_smoothVectors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:50:58.086154+00:00
-- url     : https://prove2.me/theorems/cbbf49da-1e08-53b0-8357-a2fc6f0f80f8
-- title:
--   GL2 Classical: translate Span Cusp le smooth Vectors
-- statement:
--   The GL2 Classical construction uses the translate Span Cusp le smooth Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenformTranslatesIrreducible.lean#L38-L46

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

theorem GroundTheory.Automorphic.GL2Classical.translateSpanCusp_le_smoothVectors (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    translateSpanCusp f ≤ smoothVectors (finRepCusp ℚ 2) := by sorry
