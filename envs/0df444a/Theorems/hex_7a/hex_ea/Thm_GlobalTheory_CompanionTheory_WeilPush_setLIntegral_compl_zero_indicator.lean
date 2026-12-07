-- Prove2me | Theorems.hex_7a.hex_ea.Thm_GlobalTheory_CompanionTheory_WeilPush_setLIntegral_compl_zero_indicator
-- name    : GlobalTheory.CompanionTheory.WeilPush.setLIntegral_compl_zero_indicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:00.609643+00:00
-- url     : https://prove2.me/theorems/7aead53a-1cfa-5d68-87c8-690253114af2
-- title:
--   Weil Push: set LIntegral compl zero indicator
-- statement:
--   The Weil Push construction uses the set LIntegral compl zero indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L19-L24

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_a6.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormGaussIntegralSign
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPush
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

theorem GlobalTheory.CompanionTheory.WeilPush.setLIntegral_compl_zero_indicator {T : Set K} (hT : MeasurableSet T) :
    ∫⁻ x in {0}ᶜ, T.indicator 1 x ∂(haarIntegers K) = haarIntegers K T := by sorry
