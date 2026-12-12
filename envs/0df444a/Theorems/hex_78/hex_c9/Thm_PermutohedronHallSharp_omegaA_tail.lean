-- Prove2me | Theorems.hex_78.hex_c9.Thm_PermutohedronHallSharp_omegaA_tail
-- name    : PermutohedronHallSharp.omegaA_tail
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:26:12.203747+00:00
-- url     : https://prove2.me/theorems/78c9b911-3d69-5002-85ca-42271d46699c
-- title:
--   Omega A tail: Exact linear tail formula for all `s >= 6`
-- statement:
--   Exact linear tail formula for all `s >= 6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.omegaA_tail` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L71-L76

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.omegaA_tail (s : Nat) (hs : s ≥ 6) :
    omegaA s = 150 * (Int.ofNat s - 1) := by sorry
