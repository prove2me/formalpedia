-- Prove2me | Theorems.hex_53.hex_89.Thm_PathJoinMonoid_T18_six_cycle_C6_exponential_escape
-- name    : PathJoinMonoid.T18_six_cycle_C6_exponential_escape
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:54.283978+00:00
-- url     : https://prove2.me/theorems/53899dbb-28b9-508d-b12d-57e241e22d4e
-- title:
--   T18 six cycle C6 exponential escape (ARR-2026-37R6F4Q2RY8Z6TNR)
-- statement:
--   Formalized theorem `PathJoinMonoid.T18_six_cycle_C6_exponential_escape` from **Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants** (`ARR-2026-37R6F4Q2RY8Z6TNR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L252-L260

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T18_six_cycle_C6_exponential_escape (k : Nat) :
    mpow ⟨-4, 0, 0, -1⟩ k = ⟨neg4pow k, 0, 0, neg1pow k⟩ := by sorry
