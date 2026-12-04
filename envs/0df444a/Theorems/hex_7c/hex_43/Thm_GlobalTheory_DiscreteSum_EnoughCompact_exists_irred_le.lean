-- Prove2me | Theorems.hex_7c.hex_43.Thm_GlobalTheory_DiscreteSum_EnoughCompact_exists_irred_le
-- name    : GlobalTheory.DiscreteSum.EnoughCompact.exists_irred_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:49.361487+00:00
-- url     : https://prove2.me/theorems/7c433f3e-79c4-52e6-ab60-2700524c9a2a
-- title:
--   Enough Compact: exists irred le
-- statement:
--   The Enough Compact construction uses the exists irred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L108-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsCompactOperatorOfIsHilbertSchmidt.lean#L108-L132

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

theorem GlobalTheory.DiscreteSum.EnoughCompact.exists_irred_le (hρ : IsUnitaryRep ρ) (h : EnoughCompact ρ) (hW : IsSubrep ρ W) (h0 : W ≠ ⊥) :
    ∃ X ≤ W, IsIrredSubrep ρ X := by sorry
