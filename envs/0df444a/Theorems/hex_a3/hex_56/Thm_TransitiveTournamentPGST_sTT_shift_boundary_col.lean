-- Prove2me | Theorems.hex_a3.hex_56.Thm_TransitiveTournamentPGST_sTT_shift_boundary_col
-- name    : TransitiveTournamentPGST.sTT_shift_boundary_col
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:06.499162+00:00
-- url     : https://prove2.me/theorems/a3562772-cbbe-572a-a9c6-41c9a47aae94
-- title:
--   S TT shift boundary col (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.sTT_shift_boundary_col` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L76-L82

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT_shift_boundary_col (n i : Nat) (hi : i + 1 < n) :
    sTT (i + 1) 0 = - sTT i (n - 1) := by sorry
