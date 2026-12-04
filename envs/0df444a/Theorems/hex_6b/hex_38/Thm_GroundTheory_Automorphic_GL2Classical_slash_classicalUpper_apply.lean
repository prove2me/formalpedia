-- Prove2me | Theorems.hex_6b.hex_38.Thm_GroundTheory_Automorphic_GL2Classical_slash_classicalUpper_apply
-- name    : GroundTheory.Automorphic.GL2Classical.slash_classicalUpper_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:59.618661+00:00
-- url     : https://prove2.me/theorems/6b385b14-600d-5d75-9175-e7183830ac69
-- title:
--   GL2 Classical: slash classical Upper apply
-- statement:
--   The GL2 Classical construction uses the slash classical Upper apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L35-L48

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

theorem GroundTheory.Automorphic.GL2Classical.slash_classicalUpper_apply (f : ℍ → ℂ) (j : ℤ) (τ : ℍ) :
    (f ∣[k] toReal (classicalUpper p j)) τ =
      (p : ℂ)⁻¹ * f (toReal (classicalUpper p j) • τ) := by sorry
