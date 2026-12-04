-- Prove2me | Theorems.hex_c9.hex_25.Thm_GroundTheory_Automorphic_GL2Classical_qParam_one_pow_smul_classicalUpper
-- name    : GroundTheory.Automorphic.GL2Classical.qParam_one_pow_smul_classicalUpper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:20.859134+00:00
-- url     : https://prove2.me/theorems/c925a27a-0167-5f5d-bd07-7d27285641eb
-- title:
--   GL2 Classical: q Param one pow smul classical Upper
-- statement:
--   The GL2 Classical construction uses the q Param one pow smul classical Upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L96-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L96-L102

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
local notation "𝕢₁" => Function.Periodic.qParam 1

theorem GroundTheory.Automorphic.GL2Classical.qParam_one_pow_smul_classicalUpper (j : ℕ) (τ : ℍ) (m : ℕ) :
    𝕢₁ ((toReal (classicalUpper p (j : ℤ)) • τ : ℍ) : ℂ) ^ m =
      Complex.exp (2 * π * I * (τ : ℂ) * m / p) * Complex.exp (2 * π * I * ((j : ℂ) * m) / p) := by sorry
