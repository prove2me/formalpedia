-- Prove2me | Theorems.hex_95.hex_1f.Thm_TransitiveTournamentPGST_sTT_shift_boundary_row
-- name    : TransitiveTournamentPGST.sTT_shift_boundary_row
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:16:54.832009+00:00
-- url     : https://prove2.me/theorems/951f3e91-2242-5d3c-92a3-70a58d2e8840
-- title:
--   S TT shift boundary row (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.sTT_shift_boundary_row` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L68-L74

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT_shift_boundary_row (n j : Nat) (hj : j + 1 < n) :
    sTT 0 (j + 1) = - sTT (n - 1) j := by sorry
