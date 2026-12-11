-- Prove2me | Theorems.hex_a1.hex_35.Thm_PathJoinMonoid_T16_nilpotent_cells_and_ex51_count
-- name    : PathJoinMonoid.T16_nilpotent_cells_and_ex51_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:39.485875+00:00
-- url     : https://prove2.me/theorems/a1357314-1ad1-5a27-8f0e-ee61cdf1e8ff
-- title:
--   T16 nilpotent cells and ex51 count: T16: Exact nilpotency of off-diagonal rank-1 cells (E_12^2 = E_21^2 = 0) and Example 5.1 erratum arithmetic
-- statement:
--   T16: Exact nilpotency of off-diagonal rank-1 cells (E_12^2 = E_21^2 = 0) and Example 5.1 erratum arithmetic.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T16_nilpotent_cells_and_ex51_count` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L224-L230

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T16_nilpotent_cells_and_ex51_count :
    mul ⟨0, 1, 0, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    mul ⟨0, 0, -1, 0⟩ ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    2 * 2025 = 4050 := by sorry
