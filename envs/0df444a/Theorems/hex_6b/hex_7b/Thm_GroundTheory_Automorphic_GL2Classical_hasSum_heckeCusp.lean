-- Prove2me | Theorems.hex_6b.hex_7b.Thm_GroundTheory_Automorphic_GL2Classical_hasSum_heckeCusp
-- name    : GroundTheory.Automorphic.GL2Classical.hasSum_heckeCusp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:54:20.352586+00:00
-- url     : https://prove2.me/theorems/6b7bbcfc-923b-5213-b65a-6ebf853cf5ac
-- title:
--   GL2 Classical: has Sum hecke Cusp
-- statement:
--   The GL2 Classical construction uses the has Sum hecke Cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L117-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/EigenQExpansion.lean#L117-L194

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

theorem GroundTheory.Automorphic.GL2Classical.hasSum_heckeCusp (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ) :
    HasSum (fun n => heckeCoeff N p k (fun m => (qExpansion 1 f).coeff m) n * 𝕢₁ (τ : ℂ) ^ n)
      (heckeCusp N p k f τ) := by sorry
