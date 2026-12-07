-- Prove2me | Theorems.hex_d3.hex_c5.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_whittaker_torus_gauge_estimate
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.whittaker_torus_gauge_estimate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:33.665681+00:00
-- url     : https://prove2.me/theorems/d3c5e076-6236-50d0-a04b-41d5c4772fea
-- title:
--   Damped Whittaker Gauge: whittaker torus gauge estimate
-- statement:
--   The Damped Whittaker Gauge construction uses the whittaker torus gauge estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L243-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L243-L302

import Mathlib
import Definitions.hex_34.hex_06.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_WhittakerModelGL2
import Definitions.hex_54.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGaugeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedWhittakerGauge
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.whittaker_torus_gauge_estimate (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (ψ : AddChar F Circle) (hψ : IsStd ψ) (μ₁ μ₂ : Fˣ →* ℂˣ) (h₁ : IsUnit1 μ₁) (h₂ : IsUnit1 μ₂)
    (φ : (Fin 2 → F) → ℂ) (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F) (ε : ℝ) (hε : 0 < ε) :
    ∃ C B : ℝ, ∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2,
      ‖W2 ψ μ₁ μ₂ φ (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ (1 / 2 - ε) ∧
        (W2 ψ μ₁ μ₂ φ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B) := by sorry
