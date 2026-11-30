-- Prove2me | Theorems.hex_d8.hex_e6.Thm_GlobalTheory_exists_measurable_invariant_modification_of_closedSubgroup
-- name    : GlobalTheory.exists_measurable_invariant_modification_of_closedSubgroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:48.56375+00:00
-- url     : https://prove2.me/theorems/d8e65965-a7fa-4355-8d89-9e001388dc36
-- title:
--   Global Theory: exists measurable invariant modification of closed Subgroup
-- statement:
--   The Global Theory construction uses the exists measurable invariant modification of closed Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantMeasurableModification.lean#L7-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantMeasurableModification.lean#L7-L74

import Mathlib
import Definitions.hex_d3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasurableModification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory

theorem GlobalTheory.exists_measurable_invariant_modification_of_closedSubgroup :
    ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K] (M : Subgroup K) (μK : Measure K),
    IsClosed (M : Set K) → μK.IsHaarMeasure → ∀ φ : K → ℝ≥0∞, AEMeasurable φ μK → (∀ m ∈ M, ∀ k : K, φ (m * k) = φ k) →
    ∃ ψ : K → ℝ≥0∞, ∃ N : Set K, Measurable ψ ∧ MeasurableSet N ∧ μK N = 0 ∧ (∀ m ∈ M, ∀ k : K, m * k ∈ N ↔ k ∈ N) ∧
      (∀ m ∈ M, ∀ k : K, ψ (m * k) = ψ k) ∧ ∀ k, k ∉ N → φ k = ψ k := by sorry
