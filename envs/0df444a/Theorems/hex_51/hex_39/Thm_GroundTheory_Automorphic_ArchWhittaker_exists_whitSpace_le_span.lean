-- Prove2me | Theorems.hex_51.hex_39.Thm_GroundTheory_Automorphic_ArchWhittaker_exists_whitSpace_le_span
-- name    : GroundTheory.Automorphic.ArchWhittaker.exists_whitSpace_le_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:39.420278+00:00
-- url     : https://prove2.me/theorems/51399bbe-21d6-4798-b35a-cd3325ffde9a
-- title:
--   Arch Whittaker: exists whit Space le span
-- statement:
--   The Arch Whittaker construction uses the exists whit Space le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L265-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Uniqueness.lean#L265-L349

import Mathlib
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Definitions.hex_ca.hex_38.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Uniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H}

theorem GroundTheory.Automorphic.ArchWhittaker.exists_whitSpace_le_span (hσ : σ.IsIrreducible) {ψ : ℝ → ℂ}
    (hmul : ∀ x y, ψ (x + y) = ψ x * ψ y) (hnorm : ∀ x, ‖ψ x‖ = 1) (hne : ∃ x, ψ x ≠ 1) :
    ∃ l₀, whitSpace σ ψ ≤ Submodule.span ℂ {l₀} := by sorry
