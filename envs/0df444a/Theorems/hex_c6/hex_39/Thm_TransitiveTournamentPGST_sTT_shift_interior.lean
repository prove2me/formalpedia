-- Prove2me | Theorems.hex_c6.hex_39.Thm_TransitiveTournamentPGST_sTT_shift_interior
-- name    : TransitiveTournamentPGST.sTT_shift_interior
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:16:46.965315+00:00
-- url     : https://prove2.me/theorems/c639c7ce-da37-5bc8-bd39-bfd2aac00f76
-- title:
--   S TT shift interior: Entrywise negacyclic shift invariance:
-- statement:
--   Entrywise negacyclic shift invariance:
--       S_{TT_n}(i+1, j+1) = S_{TT_n}(i, j) for interior indices, and
--       S_{TT_n}(0, j+1) = - S_{TT_n}(n-1, j) (Wait: for j < n-1, 0 < j+1 gives +1
--       and n-1 > j gives -1, so +1 = -(-1)!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.sTT_shift_interior` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L52-L66

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.sTT_shift_interior (i j : Nat) : sTT (i + 1) (j + 1) = sTT i j := by sorry
