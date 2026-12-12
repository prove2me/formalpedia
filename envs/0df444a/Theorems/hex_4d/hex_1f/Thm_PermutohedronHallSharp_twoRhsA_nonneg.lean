-- Prove2me | Theorems.hex_4d.hex_1f.Thm_PermutohedronHallSharp_twoRhsA_nonneg
-- name    : PermutohedronHallSharp.twoRhsA_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:53.224014+00:00
-- url     : https://prove2.me/theorems/4d1f76e1-62fd-584c-adae-6c92a318c8d7
-- title:
--   Two Rhs A nonneg: Universal nonnegativity of the pair-inequality RHS for ALL `x, y >= 1`
-- statement:
--   Universal nonnegativity of the pair-inequality RHS for ALL `x, y >= 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.twoRhsA_nonneg` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L91-L97

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.twoRhsA_nonneg (x y : Nat) (hx : x ≥ 1) (hy : y ≥ 1) :
    twoRhsA x y ≥ 0 := by sorry
