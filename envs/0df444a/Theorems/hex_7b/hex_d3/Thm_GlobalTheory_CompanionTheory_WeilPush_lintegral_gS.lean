-- Prove2me | Theorems.hex_7b.hex_d3.Thm_GlobalTheory_CompanionTheory_WeilPush_lintegral_gS
-- name    : GlobalTheory.CompanionTheory.WeilPush.lintegral_gS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:25:53.301708+00:00
-- url     : https://prove2.me/theorems/7bd3e30c-9053-5c39-81af-5f6afe1d5578
-- title:
--   Weil Push: lintegral g S
-- statement:
--   The Weil Push construction uses the lintegral g S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L42-L49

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
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
  [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]

theorem GlobalTheory.CompanionTheory.WeilPush.lintegral_gS {S : Set F} (hS : MeasurableSet S) :
    ∫⁻ u : Fˣ, gS S (u : F) ∂(multHaar F) = multHaarConst F * haarIntegers F S := by sorry
