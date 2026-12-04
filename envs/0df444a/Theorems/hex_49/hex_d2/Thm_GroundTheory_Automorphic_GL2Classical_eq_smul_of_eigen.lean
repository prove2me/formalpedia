-- Prove2me | Theorems.hex_49.hex_d2.Thm_GroundTheory_Automorphic_GL2Classical_eq_smul_of_eigen
-- name    : GroundTheory.Automorphic.GL2Classical.eq_smul_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:22.536376+00:00
-- url     : https://prove2.me/theorems/49d25582-d17d-5061-a9e7-9156d7012ec3
-- title:
--   GL2 Classical: eq smul of eigen
-- statement:
--   The GL2 Classical construction uses the eq smul of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L272-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L272-L280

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

theorem GroundTheory.Automorphic.GL2Classical.eq_smul_of_eigen (f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (ev : ℕ → ℂ)
    (hf : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k f = ev p • f)
    (hg : ∀ (p : ℕ) [Fact p.Prime], heckeCusp N p k g = ev p • g)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) : g = (qExpansion 1 g).coeff 1 • f := by sorry
