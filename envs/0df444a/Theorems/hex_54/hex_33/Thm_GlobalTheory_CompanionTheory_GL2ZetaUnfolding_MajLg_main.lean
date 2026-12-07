-- Prove2me | Theorems.hex_54.hex_33.Thm_GlobalTheory_CompanionTheory_GL2ZetaUnfolding_MajLg_main
-- name    : GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:55:12.496196+00:00
-- url     : https://prove2.me/theorems/543302d8-2348-5754-adf7-d1dff113125f
-- title:
--   Maj Lg: main
-- statement:
--   The Maj Lg construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L269-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIntegralDominatedBound.lean#L269-L307

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_6c.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gauge
import Definitions.hex_d4.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaHaarMeasureDecomposition
import Definitions.hex_a0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalZetaOfAnnulusFunction
import Definitions.hex_fd.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerBoundOnBoundedRows
import Definitions.hex_84.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIntegralDominatedBound
import Theorems.hex_c5.hex_1f.Thm_GlobalTheory_CompanionTheory_IwaHaar_main
import Theorems.hex_47.hex_60.Thm_GlobalTheory_CompanionTheory_LocalTestVectors_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2ZetaUnfolding
open scoped ValuativeRel
noncomputable section
open GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg

theorem GlobalTheory.CompanionTheory.GL2ZetaUnfolding.MajLg.main : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₂ : GL (Fin 2) F → ℂ), Continuous W₂ →
  (∀ x g, ‖W₂ (uni2 x * g)‖ = ‖W₂ g‖) → (∀ (a : Fˣ) g, ‖W₂ (dg2 a a * g)‖ = ‖W₂ g‖) →
  ∀ (τ R C B δ : ℝ), 0 ≤ C → 0 < R →
  (∀ (a : Fˣ), ∀ k ∈ GLnLocal.integralGL F 2, ‖W₂ (dg2 a 1 * k)‖ ≤ C * (modulus (a : F) : ℝ) ^ δ ∧
    (W₂ (dg2 a 1 * k) ≠ 0 → (modulus (a : F) : ℝ) ≤ B)) →
  ∃ D : ENNReal, D ≠ ⊤ ∧ ∀ a : Fˣ, large₂ ψ W₂ τ R a ≤ D * ∫⁻ a' : Fˣ, ∫⁻ b' : Fˣ,
    {q : Fˣ × Fˣ | (modulus (q.2 : F) : ℝ) ≤ R ∧ (modulus ((q.1 * q.2 : Fˣ) : F) : ℝ) ≤ R ∧
        (modulus ((a * q.1 : Fˣ) : F) : ℝ) ≤ B}.indicator
      (fun q => ENNReal.ofReal ((modulus ((a * q.1 : Fˣ) : F) : ℝ) ^ δ * (modulus (q.1 : F) : ℝ) ^ (τ - 1 / 2) *
        (modulus (q.2 : F) : ℝ) ^ (2 * τ))) (a', b') ∂multHaar F ∂multHaar F := by sorry
