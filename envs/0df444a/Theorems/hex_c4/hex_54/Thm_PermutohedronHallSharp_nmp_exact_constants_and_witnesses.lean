-- Prove2me | Theorems.hex_c4.hex_54.Thm_PermutohedronHallSharp_nmp_exact_constants_and_witnesses
-- name    : PermutohedronHallSharp.nmp_exact_constants_and_witnesses
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:47.088518+00:00
-- url     : https://prove2.me/theorems/c4542d96-8b91-59da-bb0a-25e71e18a80d
-- title:
--   Nmp exact constants and witnesses: Exact integer non-asymptotic threshold constant `(9/8)^10 > 3 > e`,
-- statement:
--   Exact integer non-asymptotic threshold constant `(9/8)^10 > 3 > e`,
--       plus exact singleton `(n=12, j=2)` and balanced-orbit `M=7` `(n=20, j=3)` witnesses.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.nmp_exact_constants_and_witnesses` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L458-L464

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.nmp_exact_constants_and_witnesses :
    (9 ^ 10 > 3 * 8 ^ 10) ∧
    (124 * 4094 < 519156) ∧
    (123446568960 * 3483638676 < 399072960 * 1085570781624) := by sorry
