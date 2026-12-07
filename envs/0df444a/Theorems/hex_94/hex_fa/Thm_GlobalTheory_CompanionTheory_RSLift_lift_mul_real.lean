-- Prove2me | Theorems.hex_94.hex_fa.Thm_GlobalTheory_CompanionTheory_RSLift_lift_mul_real
-- name    : GlobalTheory.CompanionTheory.RSLift.lift_mul_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:37.230784+00:00
-- url     : https://prove2.me/theorems/94fa8c00-2fa1-582c-8ee0-0c79dbcb5a9d
-- title:
--   RSLift: lift mul real
-- statement:
--   The RSLift construction uses the lift mul real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L201-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L201-L214

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.AdelicGLn
open CongruenceSubgroup
open scoped NumberField.AdeleRing ValuativeRel MatrixGroups ModularForm Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLift
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
variable (N : ℕ) [NeZero N]
variable {N}
variable (χ : DirichletCharacter ℂ N)
variable {χ} {A : GL (Fin 2) ℝ → ℂ}

theorem GlobalTheory.CompanionTheory.RSLift.lift_mul_real (hA : Auto χ A) (g : AdelicGL ℚ 2) {y : GL (Fin 2) ℝ} (hy : 0 < y.det.val) {c : ℂ}
    (hc : ∀ h : GL (Fin 2) ℝ, 0 < h.det.val → A (h * y) = c * A h) :
    lift χ A (g * realEmb y) = c * lift χ A g := by sorry
