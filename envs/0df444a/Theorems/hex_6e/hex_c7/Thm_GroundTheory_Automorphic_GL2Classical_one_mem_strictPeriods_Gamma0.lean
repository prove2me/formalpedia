-- Prove2me | Theorems.hex_6e.hex_c7.Thm_GroundTheory_Automorphic_GL2Classical_one_mem_strictPeriods_Gamma0
-- name    : GroundTheory.Automorphic.GL2Classical.one_mem_strictPeriods_Gamma0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:49:47.835135+00:00
-- url     : https://prove2.me/theorems/6ec7a604-042a-5d49-98f1-737d1665f052
-- title:
--   GL2 Classical: one mem strict Periods Gamma0
-- statement:
--   The GL2 Classical construction uses the one mem strict Periods Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L21-L31

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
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
open scoped MatrixGroups ModularForm Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
omit [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.one_mem_strictPeriods_Gamma0 :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by sorry
