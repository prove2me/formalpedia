-- Prove2me | Theorems.hex_70.hex_a4.Thm_GroundTheory_Automorphic_GL2Classical_eq_zero_of_qExpansion_coeff
-- name    : GroundTheory.Automorphic.GL2Classical.eq_zero_of_qExpansion_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:32.245999+00:00
-- url     : https://prove2.me/theorems/70a4d628-b492-5983-b370-146819870fd0
-- title:
--   GL2 Classical: eq zero of q Expansion coeff
-- statement:
--   The GL2 Classical construction uses the eq zero of q Expansion coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L225-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L225-L231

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

theorem GroundTheory.Automorphic.GL2Classical.eq_zero_of_qExpansion_coeff (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (h : ∀ n, (qExpansion 1 f).coeff n = 0) : f = 0 := by sorry
