-- Prove2me | Theorems.hex_68.hex_ea.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_bound_tensor
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_bound_tensor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:20.932497+00:00
-- url     : https://prove2.me/theorems/68eabb45-1d01-5074-b67e-ce0d857cf96a
-- title:
--   Epstein Tensor Bound: exists bound tensor
-- statement:
--   The Epstein Tensor Bound construction uses the exists bound tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L137-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L137-L191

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

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_bound_tensor (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) {g : (Fin 2 → Af) → ℂ}
    (hg : g ∈ finiteSchwartzBruhat2 ℚ) (τ : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ L : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ, 0 ≤ C ∧ 2 * τ + 2 < k ∧
      ∀ (z : Jd) (κ : G2), κ ∈ (maxCompact : Subgroup G2) →
        ‖schwartzBruhatTensor2 φ g (lrow z κ)‖ * md z ^ τ ≤
          C * (infiniteZetaBound τ k (toInfinite ℚ z) * finiteZetaBound L τ (toFinite ℚ z)) := by sorry
