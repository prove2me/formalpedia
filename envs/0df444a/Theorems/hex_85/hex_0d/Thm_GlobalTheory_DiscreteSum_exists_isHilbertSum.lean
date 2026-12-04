-- Prove2me | Theorems.hex_85.hex_0d.Thm_GlobalTheory_DiscreteSum_exists_isHilbertSum
-- name    : GlobalTheory.DiscreteSum.exists_isHilbertSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:46.700901+00:00
-- url     : https://prove2.me/theorems/850d264d-70dd-56b7-a9c1-891025c0b792
-- title:
--   Discrete Sum: exists is Hilbert Sum
-- statement:
--   The Discrete Sum construction uses the exists is Hilbert Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L134-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L134-L150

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

theorem GlobalTheory.DiscreteSum.exists_isHilbertSum (hρ : IsUnitaryRep ρ) (h : ∀ W, IsSubrep ρ W → W ≠ ⊥ → ∃ X ≤ W, IsIrredSubrep ρ X) :
    ∃ (ι : Type) (W : ι → Submodule ℂ K), (∀ i, IsIrredSubrep ρ (W i)) ∧
      IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ := by sorry
