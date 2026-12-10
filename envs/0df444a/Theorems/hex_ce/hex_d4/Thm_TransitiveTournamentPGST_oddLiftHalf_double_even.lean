-- Prove2me | Theorems.hex_ce.hex_d4.Thm_TransitiveTournamentPGST_oddLiftHalf_double_even
-- name    : TransitiveTournamentPGST.oddLiftHalf_double_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:18:18.591402+00:00
-- url     : https://prove2.me/theorems/ced485ce-7904-5ff6-a52f-82d678310037
-- title:
--   Odd Lift Half double even (ARR-2026-16KFYS68269MTVAE)
-- statement:
--   Formalized theorem `TransitiveTournamentPGST.oddLiftHalf_double_even` from **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L224-L228

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.oddLiftHalf_double_even (n d : Nat) (hd : d % 2 = 0) :
    2 * oddLiftHalf n d = d := by sorry
