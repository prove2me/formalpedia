-- Prove2me | Theorems.hex_95.hex_eb.Thm_PermutohedronHallSharp_case_a_farkas_rigidity_unique
-- name    : PermutohedronHallSharp.case_a_farkas_rigidity_unique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:28:10.824289+00:00
-- url     : https://prove2.me/theorems/95eb359c-c779-5118-b471-ac507fc70419
-- title:
--   Case a farkas rigidity unique (ARR-2026-7BPERK0VQE8JCTNF)
-- statement:
--   Formalized theorem `PermutohedronHallSharp.case_a_farkas_rigidity_unique` from **Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Permutohedron** (`ARR-2026-7BPERK0VQE8JCTNF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L209-L259

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.case_a_farkas_rigidity_unique
    (lamNum lamDen k11 k12 k13 k22 k44 : Int)
    (hk44 : k44 ≥ 0)
    (h11 : 2 * k11 ≤ 2 * lamDen - 2 * lamNum)
    (h12 : 2 * k12 ≤ (2 * k11) + 2 * lamDen - 3 * lamNum)
    (h13 : 2 * k13 ≤ (6 * k12) + 2 * lamDen - 4 * lamNum)
    (h22 : 2 * k22 ≤ 2 * (2 * k11) + 2 * lamDen - 4 * lamNum)
    (h44 : 2 * k44 ≤ 2 * (8 * k13 + 6 * k22) + 2 * lamDen - 8 * lamNum)
    (heq : 104 * lamNum = 75 * lamDen) :
    k44 = 0 ∧
    104 * k11 = 29 * lamDen ∧
    208 * k12 = 41 * lamDen ∧
    208 * k13 = 31 * lamDen ∧
    208 * k22 = 24 * lamDen ∧
    208 * (2 * k11) = 116 * lamDen ∧
    208 * (6 * k12) = 246 * lamDen ∧
    208 * (8 * k13 + 6 * k22) = 392 * lamDen := by sorry
