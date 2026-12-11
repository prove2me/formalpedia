-- Prove2me | Theorems.hex_94.hex_2e.Thm_PathJoinMonoid_T02_mat_mul_identity
-- name    : PathJoinMonoid.T02_mat_mul_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:26:00.635503+00:00
-- url     : https://prove2.me/theorems/942e9fef-75a9-5105-b595-876b4f8b956b
-- title:
--   T02 mat mul identity: T02: Identity laws for I_2 = ⟨1,0,0,1⟩
-- statement:
--   T02: Identity laws for I_2 = ⟨1,0,0,1⟩.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T02_mat_mul_identity` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L86-L91

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T02_mat_mul_identity (x : Mat2) :
    mul ⟨1, 0, 0, 1⟩ x = x ∧ mul x ⟨1, 0, 0, 1⟩ = x := by sorry
