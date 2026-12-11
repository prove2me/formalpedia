-- Prove2me | Theorems.hex_5e.hex_b7.Thm_SLkWildCore_sl2_orthog_nonunit_col
-- name    : SLkWildCore.sl2_orthog_nonunit_col
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:15:45.2418+00:00
-- url     : https://prove2.me/theorems/5eb7f258-94c2-5a63-a4aa-502f17643983
-- title:
--   Sl2 orthog nonunit col (ARR-2026-2CENJW9FJX869AMT)
-- statement:
--   Formalized theorem `SLkWildCore.sl2_orthog_nonunit_col` from **Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase Transition** (`ARR-2026-2CENJW9FJX869AMT`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L129-L139

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.sl2_orthog_nonunit_col (p a b c d : Int) (hp : p ≥ 2)
    (ha : a % p = 0) (hc : c % p = 0) :
    det2 a b c d % p ≠ 1 % p := by sorry
