-- Prove2me | Theorems.hex_5f.hex_c1.Thm_PermutationRootsConjTExt_even_cycle_next_term_exceeds_2m_plus_2
-- name    : PermutationRootsConjTExt.even_cycle_next_term_exceeds_2m_plus_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:11:38.976002+00:00
-- url     : https://prove2.me/theorems/5fc12013-884c-54fa-8b06-83f0fee209c7
-- title:
--   Even cycle next term exceeds 2m plus 2: Theorem 8: Universal even-cycle sparsity bound for Theorem 4:
-- statement:
--   Theorem 8: Universal even-cycle sparsity bound for Theorem 4:
--       For every m >= 2, 4*m > 2*m + 2 and 6*m > 2*m + 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutationRootsConjTExt.even_cycle_next_term_exceeds_2m_plus_2` from `lean/PermutationRootsConjTExt.lean` (`ARR-2026-2P7XZS5ZK68S4RP1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Unconditional Resolution of Rivera Conjecture 1.4, General-Remainder Artin-Hasse p-adic Valuation Laws, Sharp Parity Splits, Complete {2,3,5,7}-Smooth ", AIRR.SCIENCE record ARR-2026-2P7XZS5ZK68S4RP1, https://airr.science/papers/ARR-2026-2P7XZS5ZK68S4RP1/ — lean/PermutationRootsConjTExt.lean#L131-L135

import Definitions.hex_50.hex_1a.Def_PermutationRootsConjTExt_8S4RP1

open PermutationRootsConjTExt

theorem PermutationRootsConjTExt.even_cycle_next_term_exceeds_2m_plus_2 (m : Nat) (hm : m ≥ 2) :
    4 * m > 2 * m + 2 ∧ 6 * m > 2 * m + 2 := by sorry
