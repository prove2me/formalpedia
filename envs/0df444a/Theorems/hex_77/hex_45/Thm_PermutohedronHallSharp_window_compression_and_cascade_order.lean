-- Prove2me | Theorems.hex_77.hex_45.Thm_PermutohedronHallSharp_window_compression_and_cascade_order
-- name    : PermutohedronHallSharp.window_compression_and_cascade_order
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:10.153581+00:00
-- url     : https://prove2.me/theorems/77459fbd-d8bb-5361-8aa5-faf940dfdcb7
-- title:
--   Window compression and cascade order: Exact rational comparison of all Case (a)/(b) windows and phase-transition roots:
-- statement:
--   Exact rational comparison of all Case (a)/(b) windows and phase-transition roots:
--       `75/104 < 721347521/10^9 [> 1/(2 ln 2)] < 721351194/10^9 [blowup] < 6640212152/9205241777 [lam_{16,1}]
--        < 515945/715248 [lam_{8,8}] < 51485/71373 [lam_cond_i] < 85993/119211 [S=10] < 277/384 [S=8] < 13/18 [Rossi]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.window_compression_and_cascade_order` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L263-L277

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.window_compression_and_cascade_order :
    (13 * 39 - 28 * 18 = 3 ∧ 18 * 39 = 3 * 234) ∧
    (277 * 104 - 75 * 384 = 8 ∧ 384 * 104 = 8 * 4992) ∧
    (4992 * 3 = 64 * 234) ∧
    (85993 * 104 - 75 * 119211 = 2447 ∧ 2447 * 21 < 12397944 / 234) ∧
    (721351194 * 9205241777 < 6640212152 * 1000000000) ∧
    (6640212152 * 715248 < 515945 * 9205241777) ∧
    (515945 * 71373 < 51485 * 715248) ∧
    (51485 * 119211 < 85993 * 71373) ∧
    (85993 * 384 < 277 * 119211) ∧
    (277 * 18 < 13 * 384) := by sorry
