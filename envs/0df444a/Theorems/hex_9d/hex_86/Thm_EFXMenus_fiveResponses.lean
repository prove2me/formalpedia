-- Prove2me | Theorems.hex_9d.hex_86.Thm_EFXMenus_fiveResponses
-- name    : EFXMenus.fiveResponses
-- status  : Open
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T09:38:30.261624+00:00
-- url     : https://prove2.me/theorems/9d86fe96-bc97-5832-b592-c88eafd2916b
-- title:
--   Proposition 5. Five responses versus a fixed partition
-- statement:
--   On ten goods let the three favored blocks have sizes 5, 4 and 1 in order. Weights range independently in [1000,1001] on the favored block and [10,11] elsewhere. Five fixed allocations suffice to choose one for each monotone fourth valuation throughout this box. For each fixed triple in the box and each fixed partition, some nonnegative additive fourth valuation defeats all reassignments.
-- source:
--   EFX for four agents and up to ten goods with two bivalued agents, Section 5, Proposition 5

import Definitions.hex_c7.hex_cb.Def_EFXMenusModel
open EFXMenus

theorem EFXMenus.fiveResponses :
    (∃ S : Finset (Allocation 10), S.card = 5 ∧
      ∀ u : Bundle 10 → ℝ, Monotone u → ∃ A ∈ S, ∀ w, Box w → Works A w u) ∧
    (∀ w, Box w → ∀ A : Allocation 10, Partition A →
      ∃ v : Row 10, (∀ g, 0 ≤ v g) ∧ ∀ σ : Equiv.Perm (Fin 4),
        ¬ Works (A ∘ σ) w (Add v)) := by sorry
