-- Prove2me | Theorems.hex_74.hex_21.Thm_PathJoinMonoid_T13_universal_tree_collapse_into_M13
-- name    : PathJoinMonoid.T13_universal_tree_collapse_into_M13
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:24.943568+00:00
-- url     : https://prove2.me/theorems/7421c987-e45b-5809-a6e8-dbdf7a6c359c
-- title:
--   T13 universal tree collapse into M13: T13: Universal Tree Collapse Theorem (parity-matching characterization of all forest matrices):
-- statement:
--   T13: Universal Tree Collapse Theorem (parity-matching characterization of all forest matrices):
--       Every matrix φ(T) whose entries obey the forest parity-matching rule
--       (even n: off-diag 0, diag ∈ {0, s} × {0, -s}; odd n: diag 0, off-diag ∈ {0, s} × {0, s})
--       maps under ψ(φ(T)) = φ(T) E_1 directly INTO M_13!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T13_universal_tree_collapse_into_M13` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L171-L200

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T13_universal_tree_collapse_into_M13 (n_mod4 : Nat) (f0 f1 f2 f3 : Bool) :
    let s : Int := if n_mod4 % 4 == 0 || n_mod4 % 4 == 1 then 1 else -1
    let phi_mat : Mat2 :=
      if n_mod4 % 2 == 0 then
        ⟨if f0 then s else 0, 0, 0, if f3 then -s else 0⟩
      else
        ⟨0, if f1 then s else 0, if f2 then s else 0, 0⟩
    M13.contains (psi phi_mat) = true := by sorry
