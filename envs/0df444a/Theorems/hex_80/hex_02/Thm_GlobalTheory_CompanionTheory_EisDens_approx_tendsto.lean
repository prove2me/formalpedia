-- Prove2me | Theorems.hex_80.hex_02.Thm_GlobalTheory_CompanionTheory_EisDens_approx_tendsto
-- name    : GlobalTheory.CompanionTheory.EisDens.approx_tendsto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:06:54.606496+00:00
-- url     : https://prove2.me/theorems/8002897a-b807-5385-8530-5b61e12343e5
-- title:
--   Eis Dens: approx tendsto
-- statement:
--   The Eis Dens construction uses the approx tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L75-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L75-L121

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens

theorem GlobalTheory.CompanionTheory.EisDens.approx_tendsto {X : Type} [MeasurableSpace X] (m : ℕ → Measure X) (ν : Measure X)
    (f : X → ℂ) (b : X → ℝ) (c : ℝ) (hf : ∀ j, Integrable f (m j)) (hb : ∀ j, Integrable b (m j))
    (hbc : Tendsto (fun j => ∫ z, b z ∂m j) atTop (𝓝 c)) (hfν : Integrable f ν) (hbν : Integrable b ν)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ f₁ : X → ℂ, (∀ j, Integrable f₁ (m j)) ∧ Integrable f₁ ν ∧
      Tendsto (fun j => ∫ z, f₁ z ∂m j) atTop (𝓝 (∫ z, f₁ z ∂ν)) ∧ ∀ z, ‖f z - f₁ z‖ ≤ ε * b z) :
    Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry
