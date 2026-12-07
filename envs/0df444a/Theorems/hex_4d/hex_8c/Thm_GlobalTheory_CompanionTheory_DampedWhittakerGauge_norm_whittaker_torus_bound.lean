-- Prove2me | Theorems.hex_4d.hex_8c.Thm_GlobalTheory_CompanionTheory_DampedWhittakerGauge_norm_whittaker_torus_bound
-- name    : GlobalTheory.CompanionTheory.DampedWhittakerGauge.norm_whittaker_torus_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:19.224882+00:00
-- url     : https://prove2.me/theorems/4d8c7f9c-5a17-5545-b1ca-03a5e2da8215
-- title:
--   Damped Whittaker Gauge: norm whittaker torus bound
-- statement:
--   The Damped Whittaker Gauge construction uses the norm whittaker torus bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L183-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerGaugeBound.lean#L183-L241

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

theorem GlobalTheory.CompanionTheory.DampedWhittakerGauge.norm_whittaker_torus_bound {ψ : AddChar F Circle} (hψ : IsStd ψ) {μ₁ μ₂ : Fˣ →* ℂˣ} (h₁ : IsUnit1 μ₁)
    (h₂ : IsUnit1 μ₂) {φ : (Fin 2 → F) → ℂ} {N M : ℤ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hb : ∀ x, ‖φ x‖ ≤ C₀)
    (hinv : ∀ x, ∀ b ∈ GodementSectionLocal.box F N, φ (x + b) = φ x)
    (hs : ∀ x, φ x ≠ 0 → x ∈ GodementSectionLocal.box F M) (a : Fˣ) {k : GL (Fin 2) F}
    (hk : k ∈ GLnLocal.integralGL F 2) :
    ‖W2 ψ μ₁ μ₂ φ (dg2 a 1 * k)‖ ≤ (modulus (a : F) : ℝ) ^ (1 / 2 : ℝ) *
      (C₀ * (selfDualMeasure ψ).real (valBall F M) * ((N - (M - ord (a : F)) + 1).toNat : ℝ)) := by sorry
