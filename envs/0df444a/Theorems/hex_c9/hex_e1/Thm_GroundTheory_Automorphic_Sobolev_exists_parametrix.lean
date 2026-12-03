-- Prove2me | Theorems.hex_c9.hex_e1.Thm_GroundTheory_Automorphic_Sobolev_exists_parametrix
-- name    : GroundTheory.Automorphic.Sobolev.exists_parametrix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:38.743797+00:00
-- url     : https://prove2.me/theorems/c9e170d8-261f-5f40-bc7c-e60ac23a9e04
-- title:
--   Sobolev: exists parametrix
-- statement:
--   The Sobolev construction uses the exists parametrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L119-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L119-L349

import Mathlib
import Definitions.hex_32.hex_b8.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSolutions
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.exists_parametrix {m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hnm : n < 2 * m)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hA : ∀ α ∈ A, mabs α ≤ m) (ha : ∀ α ∈ A, ContDiffOn ℝ ∞ (a α) Ω)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 → prinSymbol A a m x ξ ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hx₀U : x₀ ∈ U) (hUΩ : U ⊆ Ω) :
    ∃ E β : EuclideanSpace ℝ (Fin n) → ℂ, Integrable E ∧ HasCompactSupport E ∧ tsupport E ⊆ U ∧
      ContDiffOn ℝ ∞ E {x₀}ᶜ ∧ ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ U ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ φ U →
        ∫ x, E x * diffOp A a φ x = φ x₀ - ∫ x, β x * φ x := by sorry
