-- Prove2me | Theorems.hex_53.hex_49.Thm_GlobalTheory_mem_span_indicator_lowerSets
-- name    : GlobalTheory.mem_span_indicator_lowerSets
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:15.143816+00:00
-- url     : https://prove2.me/theorems/5349500a-7fdd-48f1-88d1-aa951b790612
-- title:
--   Global Theory: mem span indicator lower Sets
-- statement:
--   The Global Theory construction uses the mem span indicator lower Sets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanIndicatorLowerSetsFinitePoset.lean#L8-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanIndicatorLowerSetsFinitePoset.lean#L8-L57

import Mathlib
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanIndicatorLowerSetsFinitePoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.mem_span_indicator_lowerSets :
    ∀ (X L : Type) [Fintype L] [PartialOrder L] (ρ : X → Option L) (Φ : X → ℂ),
      (∀ x, ρ x = none → Φ x = 0) → (∀ x x', ρ x = ρ x' → Φ x = Φ x') →
      Φ ∈ Submodule.span ℂ {Ψ | ∃ l : L, Ψ = Set.indicator {x | ∃ l', ρ x = some l' ∧ l' ≤ l}
        (fun _ => (1 : ℂ))} := by sorry
