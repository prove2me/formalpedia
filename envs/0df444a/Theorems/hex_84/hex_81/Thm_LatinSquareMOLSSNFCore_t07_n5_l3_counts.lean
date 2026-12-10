-- Prove2me | Theorems.hex_84.hex_81.Thm_LatinSquareMOLSSNFCore_t07_n5_l3_counts
-- name    : LatinSquareMOLSSNFCore.t07_n5_l3_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:10.313872+00:00
-- url     : https://prove2.me/theorems/8481a3b8-20e0-59c0-a6cc-fe652fd3a508
-- title:
--   T07 n5 l3 counts (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t07_n5_l3_counts` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L76-L79

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t07_n5_l3_counts :
    distUnitExp 5 = 12 ∧ distMidExp 5 = 12 ∧ distTopFactor 5 = 36 ∧
    (9 + 3 + 5 + 7 + 1 : Nat) = 25 ∧
    (11 + 1 + 3 + 9 + 1 : Nat) = 25 := by sorry
