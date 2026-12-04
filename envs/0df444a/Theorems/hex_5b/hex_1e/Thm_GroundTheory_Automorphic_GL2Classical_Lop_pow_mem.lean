-- Prove2me | Theorems.hex_5b.hex_1e.Thm_GroundTheory_Automorphic_GL2Classical_Lop_pow_mem
-- name    : GroundTheory.Automorphic.GL2Classical.Lop_pow_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:26.269634+00:00
-- url     : https://prove2.me/theorems/5b1ea40d-fcc3-5aa4-a66a-81a79dd7bc03
-- title:
--   GL2 Classical: Lop pow mem
-- statement:
--   The GL2 Classical construction uses the Lop pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L292-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L292-L293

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

theorem GroundTheory.Automorphic.GL2Classical.Lop_pow_mem (j : ℕ) {s : cuspForms ℚ 2} (hs : s ∈ reflSpan f) : (Lop ^ j) s ∈ weightSpan f := by sorry
