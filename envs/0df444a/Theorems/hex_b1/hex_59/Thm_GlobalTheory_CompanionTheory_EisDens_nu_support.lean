-- Prove2me | Theorems.hex_b1.hex_59.Thm_GlobalTheory_CompanionTheory_EisDens_nu_support
-- name    : GlobalTheory.CompanionTheory.EisDens.nu_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:06:42.130243+00:00
-- url     : https://prove2.me/theorems/b1591980-0c36-5535-8213-8baa01659695
-- title:
--   Eis Dens: nu support
-- statement:
--   The Eis Dens construction uses the nu support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L361-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralLeOfMinor.lean#L361-L411

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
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

theorem GlobalTheory.CompanionTheory.EisDens.nu_support (σ ν : Measure X) [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasureOnCompacts ν]
    (m : ℕ → Measure X) (Y Z : Set X) (hY : IsClosed Y) (hZ : IsClosed Z) (G : ℕ → X → ℝ)
    (hmY : ∀ j, m j Yᶜ = 0)
    (hsmall : ∀ C : Set X, IsCompact C → C ⊆ Y → Disjoint C Z → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∀ z ∈ C, G j z ≤ ε)
    (hmsm : ∀ (C : Set X) (ε : ℝ) (j : ℕ), (∀ z ∈ C, z ∈ Y → G j z ≤ ε) → 0 ≤ ε → ∀ f : X → ℝ,
      Integrable f σ → (∀ z, 0 ≤ f z) → (∀ z ∈ Y, z ∉ C → f z = 0) →
      ∫ z, f z ∂m j ≤ ε * ∫ z, f z ∂σ)
    (hVr : ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν))) :
    ν (Y ∩ Z)ᶜ = 0 := by sorry
