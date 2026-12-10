-- Prove2me | Theorems.hex_56.hex_80.Thm_TransitiveTournamentPGST_pgstOrder_landmarks
-- name    : TransitiveTournamentPGST.pgstOrder_landmarks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:47.605794+00:00
-- url     : https://prove2.me/theorems/56801607-6a41-5968-8c8e-1f25aa410633
-- title:
--   Pgst Order landmarks: Concrete landmark arithmetic classification instances (Theorem 3.2(b)-(d))
-- statement:
--   Concrete landmark arithmetic classification instances (Theorem 3.2(b)-(d)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.pgstOrder_landmarks` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L379-L396

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.pgstOrder_landmarks :
    pgstOrderFromOddPrimes 6 [3] = 3 ∧
    pgstOrderFromOddPrimes 9 [3] = 3 ∧
    pgstOrderFromOddPrimes 10 [5] = 10 ∧
    pgstOrderFromOddPrimes 14 [7] = 7 ∧
    pgstOrderFromOddPrimes 15 [3, 5] = 1 ∧
    pgstOrderFromOddPrimes 20 [5] = 10 ∧
    pgstOrderFromOddPrimes 21 [3, 7] = 3 ∧
    pgstOrderFromOddPrimes 30 [3, 5] = 1 ∧
    pgstOrderFromOddPrimes 55 [5, 11] = 5 ∧
    pgstOrderFromOddPrimes 63 [3, 7] = 3 ∧
    pgstOrderFromOddPrimes 68 [17] = 68 ∧
    pgstOrderFromOddPrimes 91 [7, 13] = 1 ∧
    pgstOrderFromOddPrimes 105 [3, 5, 7] = 1 ∧
    pgstOrderFromOddPrimes 130 [5, 13] = 2 ∧
    pgstOrderFromOddPrimes 136 [17] = 136 := by sorry
