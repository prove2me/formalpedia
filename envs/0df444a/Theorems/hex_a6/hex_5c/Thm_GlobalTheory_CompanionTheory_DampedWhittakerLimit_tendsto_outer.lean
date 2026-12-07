-- Prove2me | Theorems.hex_a6.hex_5c.Thm_GlobalTheory_CompanionTheory_DampedWhittakerLimit_tendsto_outer
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerLimit.tendsto_outer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:29:52.28767+00:00
-- url     : https://prove2.me/theorems/a65cb752-0aa7-584e-9a47-4b95533dc748
-- title:
--   Damped Whittaker Limit: tendsto outer
-- statement:
--   The Damped Whittaker Limit construction uses the tendsto outer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L59-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DampedWhittakerLimitAsTwistVanishes.lean#L59-L162

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerLimit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerLimit.tendsto_outer {Φ : (Fin 2 → F) → ℂ} (hΦ : Φ ∈ GodementSectionLocal.schwartzBruhat2 F)
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) (μ : Measure F) [μ.IsAddHaarMeasure]
    {ν : Fˣ →* ℂˣ} (hν : IsUnit1 ν) {ν' : ℕ → Fˣ →* ℂˣ} {δ : ℕ → ℝ}
    (hν' : ∀ n a, ((ν' n a : ℂˣ) : ℂ) = ((ν a : ℂˣ) : ℂ) * mp a (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ h : Fˣ, (((ν' n h)⁻¹ * (ν' n)⁻¹ h : ℂˣ) : ℂ) * mp h 1 *
        ∫ x, Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ) ∂μ ∂multHaar F) Filter.atTop
      (nhds (∫ h : Fˣ, (((ν h)⁻¹ * ν⁻¹ h : ℂˣ) : ℂ) * mp h 1 *
        ∫ x, Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ) ∂μ ∂multHaar F)) := by sorry
