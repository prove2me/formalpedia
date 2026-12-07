-- Prove2me | Theorems.hex_4a.hex_40.Thm_GlobalTheory_CompanionTheory_RSUnfold_unfold_step
-- name    : GlobalTheory.CompanionTheory.RSUnfold.unfold_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:43.740959+00:00
-- url     : https://prove2.me/theorems/4a40b7a3-ca09-586e-9cc0-b4d0c3367608
-- title:
--   RSUnfold: unfold step
-- statement:
--   The RSUnfold construction uses the unfold step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L410-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingMirabolicCosetsStatement.lean#L410-L446

import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_96.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingMirabolicCosetsStatement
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSUnfold
variable {μ : Measure G2} {𝓕 : Set G2} {H : G2 → ℝ≥0∞} {Φ : (Fin 2 → 𝔸[ℚ]) → ℝ≥0∞}
  [μ.IsMulLeftInvariant]

theorem GlobalTheory.CompanionTheory.RSUnfold.unfold_step (hF : MeasurableSet 𝓕) (hH : Measurable H) (hL : LInv H) (hΦ : Measurable Φ)
    (γs : NZ → GL (Fin 2) ℚ)
    (hγ : ∀ ξ, e0 ᵥ* ((γs ξ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = ξ.1) :
    ∫⁻ g in 𝓕, H g * ∑' ξ : NZ, Φ (row ξ.1 g) ∂μ =
      ∫⁻ g, (H g * Φ (row e0 g)) * ∑' ξ : NZ, 𝓕.indicator (1 : G2 → ℝ≥0∞) (dia2 (γs ξ)⁻¹ * g) ∂μ := by sorry
