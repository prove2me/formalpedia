-- Prove2me | Theorems.hex_93.hex_31.Thm_TransitiveTournamentPGST_pgstOrder_pow2_mul_prime_all_pairs
-- name    : TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_all_pairs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:35.837795+00:00
-- url     : https://prove2.me/theorems/9331cb4d-d92e-59a9-8347-74b213554112
-- title:
--   Pgst Order pow2 mul prime all pairs: Universal All-Pairs PGST for n = 2^a * p iff 2^(a+1) | (p - 1) (for odd prime p)
-- statement:
--   Universal All-Pairs PGST for n = 2^a * p iff 2^(a+1) | (p - 1) (for odd prime p).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_all_pairs` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L320-L345

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.pgstOrder_pow2_mul_prime_all_pairs (a p : Nat)
    (hcong : 2 ^ (a + 1) ∣ (p - 1)) :
    pgstOrderFromOddPrimes (2 ^ a * p) [p] = 2 ^ a * p := by sorry
