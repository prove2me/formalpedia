-- Prove2me | Theorems.hex_86.hex_f9.Thm_GroundTheory_Automorphic_GL2Classical_qExpansion_coeff_sub_smul
-- name    : GroundTheory.Automorphic.GL2Classical.qExpansion_coeff_sub_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:53:42.154973+00:00
-- url     : https://prove2.me/theorems/86f97f0c-8dc0-5678-af0c-25dbb4c71aa4
-- title:
--   GL2 Classical: q Expansion coeff sub smul
-- statement:
--   The GL2 Classical construction uses the q Expansion coeff sub smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L212-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L212-L223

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

theorem GroundTheory.Automorphic.GL2Classical.qExpansion_coeff_sub_smul (f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (⇑(g - c • f) : ℍ → ℂ)).coeff n = (qExpansion 1 g).coeff n - c * (qExpansion 1 f).coeff n := by sorry
