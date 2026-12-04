-- Prove2me | Theorems.hex_97.hex_a3.Thm_GlobalTheory_DiscreteSum_eq_zero_of_isHilbertSum
-- name    : GlobalTheory.DiscreteSum.eq_zero_of_isHilbertSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:07.988486+00:00
-- url     : https://prove2.me/theorems/97a3056b-a6ee-5b3c-bb6e-c684206f09b6
-- title:
--   Discrete Sum: eq zero of is Hilbert Sum
-- statement:
--   The Discrete Sum construction uses the eq zero of is Hilbert Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L180-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L180-L186

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
omit [TopologicalSpace G]

theorem GlobalTheory.DiscreteSum.eq_zero_of_isHilbertSum {ι : Type} {W : ι → Submodule ℂ K}
    (hs : IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ) {x : K} (h : ∀ i, ∀ y ∈ W i, ⟪y, x⟫_ℂ = 0) :
    x = 0 := by sorry
