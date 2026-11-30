-- Prove2me | Theorems.hex_b6.hex_9a.Thm_GlobalTheory_exists_linearIndependent_adapted_to_decreasing_chain
-- name    : GlobalTheory.exists_linearIndependent_adapted_to_decreasing_chain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T22:34:13.519106+00:00
-- url     : https://prove2.me/theorems/b69aeb46-ee0a-4a2d-979b-dc3c5a7df4a9
-- title:
--   Global Theory: exists linear Independent adapted to decreasing chain
-- statement:
--   The Global Theory construction uses the exists linear Independent adapted to decreasing chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearIndependentAdaptedToDecreasingChainA.lean#L56-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearIndependentAdaptedToDecreasingChainA.lean#L56-L79

import Mathlib
import Definitions.hex_14.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearIndependentAdaptedToDecreasingChainA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.exists_linearIndependent_adapted_to_decreasing_chain : ∀ (G : Type) [AddCommGroup G] [IsAddTorsionFree G]
    (S : ℕ → Set G), (∀ i, S (i + 1) ⊆ S i) → ∀ (N : ℕ) (r : ℕ → ℕ),
    (∀ i, ∃ e : Fin (r i) → G, LinearIndependent ℤ e ∧ ∀ j, e j ∈ S i) →
    (∀ i, r (i + 1) ≤ r i) → ∃ (e : Fin (r 0) → G) (n : Fin (r 0) → ℕ),
      LinearIndependent ℤ e ∧ (∀ j, e j ∈ S (n j)) ∧
      ∑ i ∈ Finset.range (N + 1), r i ≤ ∑ j, (n j + 1) := by sorry
