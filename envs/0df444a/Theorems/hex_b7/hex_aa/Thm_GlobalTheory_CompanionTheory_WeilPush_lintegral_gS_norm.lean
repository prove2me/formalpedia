-- Prove2me | Theorems.hex_b7.hex_aa.Thm_GlobalTheory_CompanionTheory_WeilPush_lintegral_gS_norm
-- name    : GlobalTheory.CompanionTheory.WeilPush.lintegral_gS_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:46.656701+00:00
-- url     : https://prove2.me/theorems/b7aa24c9-b426-5a4d-850d-2be2d00300fc
-- title:
--   Weil Push: lintegral g S norm
-- statement:
--   The Weil Push construction uses the lintegral g S norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L66-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormGaussIntegralSign.lean#L66-L90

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

theorem GlobalTheory.CompanionTheory.WeilPush.lintegral_gS_norm (h : Continuous (algebraMap F E)) (c : Fˣ) {S : Set F}
    (hS : MeasurableSet S) :
    ∫⁻ u : Eˣ, gS S ((c : F) * Algebra.norm F (u : E)) ∂(multHaar E) =
      multHaarConst E * ((modulus (c : F) : ENNReal) *
        haarIntegers E ((fun u : E => (c : F) * Algebra.norm F u) ⁻¹' S)) := by sorry
