-- Prove2me | Theorems.hex_cb.hex_c6.Thm_GroundTheory_Automorphic_Sobolev_exists_contDiff_comm
-- name    : GroundTheory.Automorphic.Sobolev.exists_contDiff_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:46.538131+00:00
-- url     : https://prove2.me/theorems/cbc6c66d-d9d4-5ff6-80d3-f10c7dcf244f
-- title:
--   Sobolev: exists cont Diff comm
-- statement:
--   The Sobolev construction uses the exists cont Diff comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L54-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticParametrix.lean#L54-L111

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
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.exists_contDiff_comm {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} (hT : IsLocal T) (θ : 𝓢(E, ℂ)) {k : ℝ}
    (hc : HasOrder (comm T θ) k) {u : 𝓢'(E, ℂ)} {Ω' : Set E} (hΩ' : IsOpen Ω')
    {g : E → ℂ} (hg : ContDiffOn ℝ ∞ g Ω')
    (hu : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω' → u φ = ∫ x, φ x • g x)
    (hcover : ∀ y, y ∈ Ω' ∨ ∃ V : Set E, IsOpen V ∧ y ∈ V ∧
      Distribution.IsVanishingOn (comm T θ u) V) :
    ∃ β : E → ℂ, ContDiff ℝ ∞ β ∧ ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ →
      comm T θ u φ = ∫ x, φ x • β x := by sorry
