-- Prove2me | Theorems.hex_9d.hex_2c.Thm_GroundTheory_Automorphic_GL2Classical_qExpansion_coeff_eq_of_hasSum
-- name    : GroundTheory.Automorphic.GL2Classical.qExpansion_coeff_eq_of_hasSum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:49:43.078448+00:00
-- url     : https://prove2.me/theorems/9d2c9c05-052e-5949-95e3-78c857c4ddd4
-- title:
--   GL2 Classical: q Expansion coeff eq of has Sum
-- statement:
--   The GL2 Classical construction uses the q Expansion coeff eq of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L202-L206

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
variable [Fact p.Prime]

theorem GroundTheory.Automorphic.GL2Classical.qExpansion_coeff_eq_of_hasSum (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) {b : ℕ → ℂ}
    (hb : ∀ τ : ℍ, HasSum (fun n => b n * 𝕢₁ (τ : ℂ) ^ n) (f τ)) (n : ℕ) :
    (qExpansion 1 f).coeff n = b n := by sorry
