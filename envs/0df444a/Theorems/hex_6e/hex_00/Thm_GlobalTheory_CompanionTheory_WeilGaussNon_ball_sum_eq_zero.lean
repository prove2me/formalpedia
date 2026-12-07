-- Prove2me | Theorems.hex_6e.hex_00.Thm_GlobalTheory_CompanionTheory_WeilGaussNon_ball_sum_eq_zero
-- name    : GlobalTheory.CompanionTheory.WeilGaussNon.ball_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:20.947479+00:00
-- url     : https://prove2.me/theorems/6e005537-e217-5b79-8f44-05399cfdf323
-- title:
--   Weil Gauss Non: ball sum eq zero
-- statement:
--   The Weil Gauss Non construction uses the ball sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L109-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L109-L147

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_5d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormWeilConstantValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilGaussNon
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.WeilGaussNon.ball_sum_eq_zero (hcont : Continuous (algebraMap F E)) {χ : AddChar F Circle}
    (hχ : Continuous χ) {a : F} (ha : a ≠ 0) (c : NNReal) (κ : ENNReal)
    (hm : ∀ S : Set F, MeasurableSet S →
      haarIntegers E ((Algebra.norm F : E → F) ⁻¹' S) +
        (c : ENNReal) * haarIntegers E ((fun u : E => a * Algebra.norm F u) ⁻¹' S) =
          κ * haarIntegers F S)
    {m : ℤ} {b : F} (hb : b ∈ valBall F m) (hχb : χ b ≠ 1) (ν : Measure E) [ν.IsAddHaarMeasure] :
    (∫ u in (valBall E (radius F E 1 m) : Set E), (χ (Algebra.norm F u) : ℂ) ∂ν) +
      ((c : ℝ) : ℂ) * ∫ u in (valBall E (radius F E a m) : Set E),
        (χ (a * Algebra.norm F u) : ℂ) ∂ν = 0 := by sorry
