-- Prove2me | Theorems.hex_97.hex_fd.Thm_PathJoinMonoid_T14_rank2_Z4_periodicity
-- name    : PathJoinMonoid.T14_rank2_Z4_periodicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:28:17.625195+00:00
-- url     : https://prove2.me/theorems/97fde719-1e2d-5622-a5af-48afcb3c0986
-- title:
--   T14 rank2 Z4 periodicity: T14: Exact Z_4 group structure of the rank-2 H-cell (J^4 = I_2)
-- statement:
--   T14: Exact Z_4 group structure of the rank-2 H-cell (J^4 = I_2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T14_rank2_Z4_periodicity` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L202-L208

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T14_rank2_Z4_periodicity (k : Nat) :
    mpow ⟨0, -1, 1, 0⟩ (k + 4) = mpow ⟨0, -1, 1, 0⟩ k := by sorry
