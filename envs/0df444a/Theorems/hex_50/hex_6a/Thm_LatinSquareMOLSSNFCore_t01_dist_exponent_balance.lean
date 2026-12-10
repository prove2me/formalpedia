-- Prove2me | Theorems.hex_50.hex_6a.Thm_LatinSquareMOLSSNFCore_t01_dist_exponent_balance
-- name    : LatinSquareMOLSSNFCore.t01_dist_exponent_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:08:11.998316+00:00
-- url     : https://prove2.me/theorems/506a087a-f401-5592-8f0c-1492e1c5428a
-- title:
--   T01 dist exponent balance (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t01_dist_exponent_balance` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L21-L38

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t01_dist_exponent_balance (n : Nat) (hn : 2 ≤ n) :
    distUnitExp n + distMidExp n + 1 = n * n := by sorry
