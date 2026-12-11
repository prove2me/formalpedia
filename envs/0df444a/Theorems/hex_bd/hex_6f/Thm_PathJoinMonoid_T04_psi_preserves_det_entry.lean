-- Prove2me | Theorems.hex_bd.hex_6f.Thm_PathJoinMonoid_T04_psi_preserves_det_entry
-- name    : PathJoinMonoid.T04_psi_preserves_det_entry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:26:11.60387+00:00
-- url     : https://prove2.me/theorems/bd6f077b-0a7f-5683-b4d9-82310a4849d0
-- title:
--   T04 psi preserves det entry: T04: ψ preserves the (1,1) adjacency determinant entry identically: (ψ M).a = M.a
-- statement:
--   T04: ψ preserves the (1,1) adjacency determinant entry identically: (ψ M).a = M.a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T04_psi_preserves_det_entry` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L99-L103

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T04_psi_preserves_det_entry (x : Mat2) : (psi x).a = x.a := by sorry
