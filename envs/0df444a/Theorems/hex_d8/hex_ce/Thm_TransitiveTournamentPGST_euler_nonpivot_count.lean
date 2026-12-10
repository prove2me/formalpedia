-- Prove2me | Theorems.hex_d8.hex_ce.Thm_TransitiveTournamentPGST_euler_nonpivot_count
-- name    : TransitiveTournamentPGST.euler_nonpivot_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:17:58.254856+00:00
-- url     : https://prove2.me/theorems/d8cea74b-d62b-5e4d-9e57-8807e1619ddd
-- title:
--   Euler nonpivot count: Exact count of CRT pivot coordinates equals N/2 - phi(2N)/2 for a single prime-power factor:
-- statement:
--   Exact count of CRT pivot coordinates equals N/2 - phi(2N)/2 for a single prime-power factor:
--       p^e - (p^e - p^(e-1)) = p^(e-1), and the non-pivot count equals phi(p^e) = (p-1)*p^(e-1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.euler_nonpivot_count` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L183-L191

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.euler_nonpivot_count (p e : Nat) (he : e ≥ 1) :
    p ^ e - p ^ (e - 1) = (p - 1) * p ^ (e - 1) := by sorry
