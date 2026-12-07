-- Prove2me | Theorems.hex_b6.hex_ce.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_dominant
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_dominant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:24.062916+00:00
-- url     : https://prove2.me/theorems/b6ced156-634e-5111-a5a8-ef511c56d9b8
-- title:
--   Epstein Tensor Bound: exists dominant
-- statement:
--   The Epstein Tensor Bound construction uses the exists dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L193-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L193-L218

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_dominant {Φ : (Fin 2 → 𝔸[ℚ]) → ℂ} (hΦ : Φ ∈ schwartzBruhat2 ℚ) {τ : ℝ} (hτ : 1 < τ) :
    ∃ B : Jd → ℝ, Integrable B (ideleMeasure ℚ) ∧ ∀ (z : Jd) (κ : G2),
      κ ∈ (maxCompact : Subgroup G2) → ‖Φ (lrow z κ)‖ * md z ^ τ ≤ B z := by sorry
