-- Prove2me | Theorems.hex_5e.hex_c7.Thm_SLkWildCore_sl2_orthog_nonunit_row
-- name    : SLkWildCore.sl2_orthog_nonunit_row
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:15:33.02372+00:00
-- url     : https://prove2.me/theorems/5ec77a5d-9120-5a04-acdc-68f1c6964fac
-- title:
--   Sl2 orthog nonunit row: Orthogonal independence of non-units modulo p: if p | a and p | b (row) or p | a and p | c (col),
-- statement:
--   Orthogonal independence of non-units modulo p: if p | a and p | b (row) or p | a and p | c (col),
--       then det2 a b c d is divisible by p and cannot be == 1 (mod p) for p >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.sl2_orthog_nonunit_row` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L115-L127

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.sl2_orthog_nonunit_row (p a b c d : Int) (hp : p ≥ 2)
    (ha : a % p = 0) (hb : b % p = 0) :
    det2 a b c d % p ≠ 1 % p := by sorry
