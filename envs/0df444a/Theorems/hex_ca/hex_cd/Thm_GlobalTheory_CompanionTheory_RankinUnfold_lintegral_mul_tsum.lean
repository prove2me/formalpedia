-- Prove2me | Theorems.hex_ca.hex_cd.Thm_GlobalTheory_CompanionTheory_RankinUnfold_lintegral_mul_tsum
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.lintegral_mul_tsum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:58.62933+00:00
-- url     : https://prove2.me/theorems/cacd5e68-6b91-5123-a474-fcac251a4742
-- title:
--   Rankin Unfold: lintegral mul tsum
-- statement:
--   The Rankin Unfold construction uses the lintegral mul tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L119-L123

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)

theorem GlobalTheory.CompanionTheory.RankinUnfold.lintegral_mul_tsum {ι : Type*} [Countable ι] (h : Ω → ℝ≥0∞) (f : ι → Ω → ℝ≥0∞)
    (hh : Measurable h) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ g, h g * ∑' i, f i g ∂ρ = ∑' i, ∫⁻ g, h g * f i g ∂ρ := by sorry
