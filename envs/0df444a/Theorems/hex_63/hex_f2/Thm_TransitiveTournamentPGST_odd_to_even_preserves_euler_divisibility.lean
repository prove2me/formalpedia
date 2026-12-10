-- Prove2me | Theorems.hex_63.hex_f2.Thm_TransitiveTournamentPGST_odd_to_even_preserves_euler_divisibility
-- name    : TransitiveTournamentPGST.odd_to_even_preserves_euler_divisibility
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:19:21.78394+00:00
-- url     : https://prove2.me/theorems/63f272bf-a500-503a-818f-84079ff18002
-- title:
--   Odd to even preserves euler divisibility: Key Divisibility Preservation under Odd-to-Even Lifting (Theorem 3.2):
-- statement:
--   Key Divisibility Preservation under Odd-to-Even Lifting (Theorem 3.2):
--       If n is odd, q is odd, and eulerDivisible n q d,
--       then eulerDivisible (2 * n) q (2 * oddLiftHalf n d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.odd_to_even_preserves_euler_divisibility` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L237-L309

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.odd_to_even_preserves_euler_divisibility (n q d : Nat)
    (hn : n % 2 = 1) (hq : q % 2 = 1)
    (hdiv : eulerDivisible n q d) :
    eulerDivisible (2 * n) q (2 * oddLiftHalf n d) := by sorry
