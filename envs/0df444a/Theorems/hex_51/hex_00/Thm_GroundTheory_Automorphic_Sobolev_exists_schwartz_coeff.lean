-- Prove2me | Theorems.hex_51.hex_00.Thm_GroundTheory_Automorphic_Sobolev_exists_schwartz_coeff
-- name    : GroundTheory.Automorphic.Sobolev.exists_schwartz_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:40:22.810734+00:00
-- url     : https://prove2.me/theorems/5100c922-028f-4f2c-ba7c-97574dfa9f51
-- title:
--   Sobolev: exists schwartz coeff
-- statement:
--   The Sobolev construction uses the exists schwartz coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L277-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L277-L295

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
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

theorem GroundTheory.Automorphic.Sobolev.exists_schwartz_coeff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {A : Finset (Fin n → ℕ)} {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ∀ α ∈ A, ContDiffOn ℝ ∞ (a α) Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, Metric.closedBall x₀ (2 * r) ⊆ Ω ∧ ∃ b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ α ∈ A, ∀ y ∈ Metric.closedBall x₀ r, b α y = a α y := by sorry
