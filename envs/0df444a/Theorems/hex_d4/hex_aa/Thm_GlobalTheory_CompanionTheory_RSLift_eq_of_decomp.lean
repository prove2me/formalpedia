-- Prove2me | Theorems.hex_d4.hex_aa.Thm_GlobalTheory_CompanionTheory_RSLift_eq_of_decomp
-- name    : GlobalTheory.CompanionTheory.RSLift.eq_of_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:15:02.689809+00:00
-- url     : https://prove2.me/theorems/d4aa4c9c-6a32-5676-9c02-be9f207b28d5
-- title:
--   RSLift: eq of decomp
-- statement:
--   The RSLift construction uses the eq of decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L140-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftLevel.lean#L140-L171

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

theorem GlobalTheory.CompanionTheory.RSLift.eq_of_decomp (hA : Auto χ A)
    {γ₁ γ₂ : GL (Fin 2) ℚ} {h₁ h₂ : GL (Fin 2) ℝ} {u₁ u₂ : FiniteAdelicGL ℚ 2}
    (hpos₁ : 0 < h₁.det.val) (hpos₂ : 0 < h₂.det.val) (hu₁ : u₁ ∈ Gamma0Level N)
    (hu₂ : u₂ ∈ Gamma0Level N)
    (heq : diagonal ℚ 2 γ₁ * realEmb h₁ * finEmb ℚ 2 u₁ =
      diagonal ℚ 2 γ₂ * realEmb h₂ * finEmb ℚ 2 u₂) :
    A h₁ * eta χ u₁ = A h₂ * eta χ u₂ := by sorry
