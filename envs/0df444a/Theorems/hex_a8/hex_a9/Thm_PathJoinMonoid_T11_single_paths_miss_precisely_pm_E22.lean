-- Prove2me | Theorems.hex_a8.hex_a9.Thm_PathJoinMonoid_T11_single_paths_miss_precisely_pm_E22
-- name    : PathJoinMonoid.T11_single_paths_miss_precisely_pm_E22
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:12.368362+00:00
-- url     : https://prove2.me/theorems/a8a91f97-f54e-5b2a-921c-30619e29252c
-- title:
--   T11 single paths miss precisely pm E22: T11: Exact 11-element single-path subset P_11 misses precisely {E22, -E22} in M_13
-- statement:
--   T11: Exact 11-element single-path subset P_11 misses precisely {E22, -E22} in M_13.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T11_single_paths_miss_precisely_pm_E22` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L159-L163

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T11_single_paths_miss_precisely_pm_E22 :
    P11.length = 11 ∧
    (M13.filter (fun x => !(P11.contains x))) = [⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩] := by sorry
