-- Prove2me | Theorems.hex_bf.hex_41.Thm_TransitiveTournamentPGST_pgstOrder_pow2_mul_prime_only_if
-- name    : TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_only_if
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:42.056384+00:00
-- url     : https://prove2.me/theorems/bf41243d-236a-5c8a-a11a-e0fedd5f3205
-- title:
--   Pgst Order pow2 mul prime only if: Converse: if pgstOrderFromOddPrimes (2^a * p) [p] = 2^a * p (with p odd), then 2^(a+1) | (p - 1)
-- statement:
--   Converse: if pgstOrderFromOddPrimes (2^a * p) [p] = 2^a * p (with p odd), then 2^(a+1) | (p - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_only_if` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L347-L377

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_only_if (a p : Nat) (hp : p % 2 = 1)
    (hall : pgstOrderFromOddPrimes (2 ^ a * p) [p] = 2 ^ a * p) :
    2 ^ (a + 1) ∣ (p - 1) := by sorry
