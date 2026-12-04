-- Prove2me | Theorems.hex_86.hex_6b.Thm_GroundTheory_Automorphic_GL2Classical_coe_heckeAlpha_smul
-- name    : GroundTheory.Automorphic.GL2Classical.coe_heckeAlpha_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:18.810605+00:00
-- url     : https://prove2.me/theorems/866ba5aa-2877-5cdd-8734-5dc401ae6087
-- title:
--   GL2 Classical: coe hecke Alpha smul
-- statement:
--   The GL2 Classical construction uses the coe hecke Alpha smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L69-L73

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
variable (p : ℕ) [NeZero p]

theorem GroundTheory.Automorphic.GL2Classical.coe_heckeAlpha_smul (τ : ℍ) : ((toReal (heckeAlpha p) • τ : ℍ) : ℂ) = p * τ := by sorry
