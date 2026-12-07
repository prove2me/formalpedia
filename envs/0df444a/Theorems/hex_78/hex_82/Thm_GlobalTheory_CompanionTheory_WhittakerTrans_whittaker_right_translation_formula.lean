-- Prove2me | Theorems.hex_78.hex_82.Thm_GlobalTheory_CompanionTheory_WhittakerTrans_whittaker_right_translation_formula
-- name    : GlobalTheory.CompanionTheory.WhittakerTrans.whittaker_right_translation_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:01.054493+00:00
-- url     : https://prove2.me/theorems/78829b56-0d8b-51f6-8f9a-2ea68a2cd1c3
-- title:
--   Whittaker Trans: whittaker right translation formula
-- statement:
--   The Whittaker Trans construction uses the whittaker right translation formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerRightTranslation.lean#L40-L45

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerTrans
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhittakerTrans.whittaker_right_translation_formula (ψ : AddChar F Circle) (μ₁ μ₂ : Fˣ →* ℂˣ) (φ : (Fin 2 → F) → ℂ)
    (g h : GL (Fin 2) F) :
    W2 ψ μ₁ μ₂ φ (g * h) = ((μ₂ (GeneralLinearGroup.det h) : ℂˣ) : ℂ) *
      mp (GeneralLinearGroup.det h) (1 / 2) * W2 ψ μ₁ μ₂ (rt φ h) g := by sorry
