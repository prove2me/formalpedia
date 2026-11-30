-- Prove2me | Theorems.hex_4a.hex_cd.Thm_exact_hard_query_recovery_by_weight_cuts
-- name    : exact_hard_query_recovery_by_weight_cuts
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:27:35.648135+00:00
-- url     : https://prove2.me/theorems/4acd9139-6ed4-5cb8-95ad-4f170d72e295
-- title:
--   Exact minimax recovery under a hard coordinate-query budget
-- statement:
--   A length-q+m Boolean word has a weight in a specified finite set K. A rational success threshold a/b is attainable by a finite uniform random seed and at most q coordinate queries if and only if, for every subset U of K, a times the number of words with weights in U is at most b times the number of their feasible q-bit replies. Thus the smallest reply-to-input count ratio over nonempty subfamilies is optimal. An attaining order can be fixed before seeing the input.
-- source:
--   Formalized research result, inventory entry P02-02.

import Definitions.hex_61.hex_0b.Def_B66P0202
open HardBudget
open scoped BigOperators

theorem exact_hard_query_recovery_by_weight_cuts {q m : ℕ} (K : Finset ℕ) (a b : ℕ) (hb : 0<b) : ((∀ U ⊆ K, a*(family (q+m) U).card ≤ b*(neighbors q m U).card) → 0<Fintype.card (Fin b × Equiv.Perm (Fin (q+m))) ∧ ∃ plans : Fin b × Equiv.Perm (Fin (q+m)) → Plan q m, (∀ j x y,(plans j).order x=(plans j).order y) ∧ ∀ x∈family (q+m) K, a*Fintype.card (Fin b × Equiv.Perm (Fin (q+m))) ≤ b*wins plans x) ∧ (∀ (I : Type) [Fintype I], 0<Fintype.card I → ∀ plans : I → Plan q m, (∀ x∈family (q+m) K, a*Fintype.card I ≤ b*wins plans x) → ∀ U ⊆ K, a*(family (q+m) U).card ≤ b*(neighbors q m U).card) := by sorry
