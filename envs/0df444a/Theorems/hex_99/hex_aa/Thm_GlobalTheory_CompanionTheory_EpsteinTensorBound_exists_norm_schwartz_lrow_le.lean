-- Prove2me | Theorems.hex_99.hex_aa.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_norm_schwartz_lrow_le
-- name    : GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_norm_schwartz_lrow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:27.10809+00:00
-- url     : https://prove2.me/theorems/99aa3ca6-ae0d-5efd-88e3-d220e0e91157
-- title:
--   Epstein Tensor Bound: exists norm schwartz lrow le
-- statement:
--   The Epstein Tensor Bound construction uses the exists norm schwartz lrow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L60-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EpsteinSeriesAbsoluteConvergence.lean#L60-L83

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

theorem GlobalTheory.CompanionTheory.EpsteinTensorBound.exists_norm_schwartz_lrow_le (φ : 𝓢(Fin 2 → mixedEmbedding.mixedSpace ℚ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Jd) (κ : G2), κ ∈ (maxCompact : Subgroup G2) →
      ‖φ (Adele2.infPart (lrow z κ))‖ ≤ C * ∏ w : InfinitePlace ℚ,
        ((1 + ‖((toInfinite ℚ z : (InfiniteAdeleRing ℚ)ˣ) : InfiniteAdeleRing ℚ) w‖) ^ k)⁻¹ := by sorry
