-- Prove2me | Theorems.hex_ca.hex_11.Thm_GlobalTheory_CompanionTheory_WeilGaussNon_map_facts
-- name    : GlobalTheory.CompanionTheory.WeilGaussNon.map_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:26:27.140516+00:00
-- url     : https://prove2.me/theorems/ca1101fa-00d3-5a4b-b45c-f20ff86c9fb0
-- title:
--   Weil Gauss Non: map facts
-- statement:
--   The Weil Gauss Non construction uses the map facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NonNormWeilConstantValue.lean#L82-L107

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_5d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonNormWeilConstantValue
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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

theorem GlobalTheory.CompanionTheory.WeilGaussNon.map_facts {χ : AddChar F Circle} (hχ : Continuous χ) {P : E → F} (hP : Continuous P)
    {m n : ℤ} (hpre : P ⁻¹' (valBall F m : Set F) = (valBall E n : Set E)) :
    Integrable ((valBall F m : Set F).indicator (fun x => (χ x : ℂ)))
        ((haarIntegers E).map P) ∧
      ∫ x, (valBall F m : Set F).indicator (fun x => (χ x : ℂ)) x ∂((haarIntegers E).map P) =
        ∫ u in (valBall E n : Set E), (χ (P u) : ℂ) ∂haarIntegers E := by sorry
