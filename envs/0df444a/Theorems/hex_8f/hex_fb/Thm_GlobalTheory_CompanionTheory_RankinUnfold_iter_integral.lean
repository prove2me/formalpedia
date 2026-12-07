-- Prove2me | Theorems.hex_8f.hex_fb.Thm_GlobalTheory_CompanionTheory_RankinUnfold_iter_integral
-- name    : GlobalTheory.CompanionTheory.RankinUnfold.iter_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:39.809503+00:00
-- url     : https://prove2.me/theorems/8ffb2d77-6e83-5f7b-af0e-52324a935736
-- title:
--   Rankin Unfold: iter integral
-- statement:
--   The Rankin Unfold construction uses the iter integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L144-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean#L144-L154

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
variable {K Z A X : Type*} [MeasurableSpace K] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace X] (m₁ : Measure K) (m₂ : Measure Z) (m₃ : Measure A) (m₄ : Measure X)
  [SFinite m₁] [SFinite m₂] [SFinite m₃] [SFinite m₄]

theorem GlobalTheory.CompanionTheory.RankinUnfold.iter_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K × Z × A × X → E) (hf : Integrable f (m₁.prod (m₂.prod (m₃.prod m₄)))) :
    ∫ p, f p ∂(m₁.prod (m₂.prod (m₃.prod m₄))) =
      ∫ κ, ∫ z, ∫ a, ∫ x, f (κ, z, a, x) ∂m₄ ∂m₃ ∂m₂ ∂m₁ := by sorry
