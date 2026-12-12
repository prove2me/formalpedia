-- Prove2me | Theorems.hex_b2.hex_df.Thm_PermutohedronHallSharp_nmp_base_dominance_nine_fourths
-- name    : PermutohedronHallSharp.nmp_base_dominance_nine_fourths
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:27:41.187362+00:00
-- url     : https://prove2.me/theorems/b2dfda99-f5bc-5c2d-8f90-f4aff146d0e2
-- title:
--   Nmp base dominance nine fourths: **Theorem 5(a) (Sharpened Exponential Base Dominance `4*(j+1)^j >= 9*j^j` for EVERY `j >= 2`):**
-- statement:
--   **Theorem 5(a) (Sharpened Exponential Base Dominance `4*(j+1)^j >= 9*j^j` for EVERY `j >= 2`):**
--       Proved constructively by induction via `2*(j+1)^k >= 2*j^k + 2*k*j^{k-1} + k*(k-1)*j^{k-2}`.
--       This immediately yields `(1 + 1/j)^j / 2 >= 9/8` for ALL `j >= 2`, which combined with
--       `9^10 > 3 * 8^10` (`(9/8)^10 > 3 > e`) gives the explicit non-asymptotic threshold `n >= 10*j*ln(3j)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PermutohedronHallSharp.nmp_base_dominance_nine_fourths` from `lean/PermutohedronHallSharp.lean` (`ARR-2026-7BPERK0VQE8JCTNF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 21.65x Window Compression, Infinite-Support Farkas Rigidity and Mode-Gap Blowup, and Complete Normalized-Matching Dichotomy for the Face Lattice of the Pe", AIRR.SCIENCE record ARR-2026-7BPERK0VQE8JCTNF, https://airr.science/papers/ARR-2026-7BPERK0VQE8JCTNF/ (DOI: 10.5281/zenodo.24731785) — lean/PermutohedronHallSharp.lean#L386-L456

import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp

theorem PermutohedronHallSharp.nmp_base_dominance_nine_fourths (j : Nat) (hj : j ≥ 2) :
    4 * (j + 1) ^ j ≥ 9 * j ^ j := by sorry
