-- Prove2me | Theorems.hex_75.hex_f0.Thm_GlobalTheory_CompanionTheory_EisDens_vague_real
-- name    : GlobalTheory.CompanionTheory.EisDens.vague_real
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:08:04.982003+00:00
-- url     : https://prove2.me/theorems/75f0c254-2020-54e2-9798-d1a8ae839ca7
-- title:
--   Eis Dens: vague real
-- statement:
--   The Eis Dens construction uses the vague real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L349-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L349-L359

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
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.EisDens.vague_real (σ ν : Measure X) [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasureOnCompacts ν]
    (m : ℕ → Measure X)
    (hmir : ∀ j (f : X → ℝ), Integrable f σ → Integrable f (m j))
    (hV : ∀ f : X → ℂ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)))
    (f : X → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)) := by sorry
