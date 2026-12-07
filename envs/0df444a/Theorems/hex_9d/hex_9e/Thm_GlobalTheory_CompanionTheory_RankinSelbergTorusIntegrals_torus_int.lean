-- Prove2me | Theorems.hex_9d.hex_9e.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_torus_int
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.torus_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:19.968453+00:00
-- url     : https://prove2.me/theorems/9d9e5eab-ac95-58c8-bc27-700f52657aed
-- title:
--   Rankin Selberg Torus Integrals: torus int
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the torus int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L242-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L242-L291

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.torus_int {σ C : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (M : ℤ) (T : Fˣ × Fˣ × Fˣ → ℂ) (hc : Continuous T)
    (hb : ∀ p, ‖T p‖ ≤ C * (modulus (p.1 : F) : ℝ) ^ σ)
    (hs : ∀ p, T p ≠ 0 → (p.2.1 : F) ∈ valBall F M ∧ (p.2.2 : F) ∈ valBall F M ∧
      ((p.1 * p.2.1⁻¹ : Fˣ) : F) ∈ valBall F M ∧ ((p.1 * p.2.2⁻¹ : Fˣ) : F) ∈ valBall F M) :
    Integrable T ((multHaar F).prod ((multHaar F).prod (multHaar F))) := by sorry
