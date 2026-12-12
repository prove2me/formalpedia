-- Prove2me | Theorems.hex_71.hex_e7.Thm_PermutohedronHallSharp_omegaA_le_linear
-- name    : PermutohedronHallSharp.omegaA_le_linear
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:26:01.271101+00:00
-- url     : https://prove2.me/theorems/71e7567a-6504-5987-ade5-c629a83b85b0
-- title:
--   Omega A le linear: Linear upper envelope: `Omega(s) <= 150 * (s - 1)` for every `s >= 1`
-- statement:
--   Linear upper envelope: `Omega(s) <= 150 * (s - 1)` for every `s >= 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.omegaA_le_linear` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L59-L69

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.omegaA_le_linear (s : Nat) (hs : s ≥ 1) :
    omegaA s ≤ 150 * (Int.ofNat s - 1) := by sorry
