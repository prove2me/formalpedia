-- Prove2me | Theorems.hex_be.hex_10.Thm_PathJoinMonoid_T01_mat_mul_assoc
-- name    : PathJoinMonoid.T01_mat_mul_assoc
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:25:48.02159+00:00
-- url     : https://prove2.me/theorems/be10d8b8-4135-5170-8902-8fe8027af426
-- title:
--   T01 mat mul assoc: T01: Exact associativity of 2x2 integer matrix multiplication
-- statement:
--   T01: Exact associativity of 2x2 integer matrix multiplication.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T01_mat_mul_assoc` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L66-L84

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T01_mat_mul_assoc (x y z : Mat2) : mul (mul x y) z = mul x (mul y z) := by sorry
