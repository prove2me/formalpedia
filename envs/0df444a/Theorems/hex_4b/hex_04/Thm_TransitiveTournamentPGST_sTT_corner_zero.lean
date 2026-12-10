-- Prove2me | Theorems.hex_4b.hex_04.Thm_TransitiveTournamentPGST_sTT_corner_zero
-- name    : TransitiveTournamentPGST.sTT_corner_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:18.512579+00:00
-- url     : https://prove2.me/theorems/4b04ca02-3eda-5a39-8fcb-6a0845728b19
-- title:
--   S TT corner zero (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.sTT_corner_zero` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L84-L87

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT_corner_zero (n : Nat) :
    sTT 0 0 = sTT (n - 1) (n - 1) := by sorry
