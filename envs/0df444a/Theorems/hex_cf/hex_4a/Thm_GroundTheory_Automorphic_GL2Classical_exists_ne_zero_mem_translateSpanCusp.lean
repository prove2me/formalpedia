-- Prove2me | Theorems.hex_cf.hex_4a.Thm_GroundTheory_Automorphic_GL2Classical_exists_ne_zero_mem_translateSpanCusp
-- name    : GroundTheory.Automorphic.GL2Classical.exists_ne_zero_mem_translateSpanCusp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:15:55.073489+00:00
-- url     : https://prove2.me/theorems/cf4a2aad-f55f-5664-8be0-864b4769b075
-- title:
--   GL2 Classical: exists ne zero mem translate Span Cusp
-- statement:
--   The GL2 Classical construction uses the exists ne zero mem translate Span Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L446-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L446-L487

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
variable {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)

theorem GroundTheory.Automorphic.GL2Classical.exists_ne_zero_mem_translateSpanCusp (hk : 0 < k) {W : Submodule ℂ (cuspForms ℚ 2)}
    (hW : IsGKFStable W) (hWV : W ≤ weightSpan f) (hW0 : W ≠ ⊥) :
    ∃ t ∈ translateSpanCusp f, t ≠ 0 ∧ t ∈ W := by sorry
