-- Prove2me | Theorems.hex_67.hex_19.Thm_GlobalTheory_CompanionTheory_WeilGaussNon_integral_valBall_char_eq_zero
-- name    : GlobalTheory.CompanionTheory.WeilGaussNon.integral_valBall_char_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:57.485907+00:00
-- url     : https://prove2.me/theorems/67191e30-c791-5a0a-9aee-99ff5ac6dec7
-- title:
--   Weil Gauss Non: integral val Ball char eq zero
-- statement:
--   The Weil Gauss Non construction uses the integral val Ball char eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L19-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L19-L44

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
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WeilGaussNon.integral_valBall_char_eq_zero (μ : Measure F) [μ.IsAddHaarMeasure] {χ : AddChar F Circle}
    {m : ℤ} {b : F} (hb : b ∈ valBall F m) (hχb : χ b ≠ 1) :
    ∫ x in (valBall F m : Set F), (χ x : ℂ) ∂μ = 0 := by sorry
