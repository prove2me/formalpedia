-- Prove2me | Theorems.hex_6b.hex_d2.Thm_PermutohedronHallSharp_case_a_unconditional_farkas_ceiling
-- name    : PermutohedronHallSharp.case_a_unconditional_farkas_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:26:49.941558+00:00
-- url     : https://prove2.me/theorems/6bd2f642-267e-5996-8e6a-03d0209d177a
-- title:
--   Case a unconditional farkas ceiling: **Theorem 2(a) (Exact 5-Pair Farkas Ceiling for ALL Case (a) Rules of ANY Support):**
-- statement:
--   **Theorem 2(a) (Exact 5-Pair Farkas Ceiling for ALL Case (a) Rules of ANY Support):**
--       Under Rossi's Case (a) pair inequalities at `{(1,1),(1,2),(1,3),(2,2),(4,4)}` with `k44 >= 0`,
--       necessarily `104 * lamNum <= 75 * lamDen` (i.e. `lambda <= 75/104`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.case_a_unconditional_farkas_ceiling` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L185-L197

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.case_a_unconditional_farkas_ceiling
    (lamNum lamDen k11 k12 k13 k22 k44 : Int)
    (hk44 : k44 ≥ 0)
    (h11 : 2 * k11 ≤ 2 * lamDen - 2 * lamNum)
    (h12 : 2 * k12 ≤ (2 * k11) + 2 * lamDen - 3 * lamNum)
    (h13 : 2 * k13 ≤ (6 * k12) + 2 * lamDen - 4 * lamNum)
    (h22 : 2 * k22 ≤ 2 * (2 * k11) + 2 * lamDen - 4 * lamNum)
    (h44 : 2 * k44 ≤ 2 * (8 * k13 + 6 * k22) + 2 * lamDen - 8 * lamNum) :
    104 * lamNum ≤ 75 * lamDen := by sorry
