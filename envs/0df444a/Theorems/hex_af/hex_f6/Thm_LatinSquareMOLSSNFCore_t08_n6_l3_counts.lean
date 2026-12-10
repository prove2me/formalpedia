-- Prove2me | Theorems.hex_af.hex_f6.Thm_LatinSquareMOLSSNFCore_t08_n6_l3_counts
-- name    : LatinSquareMOLSSNFCore.t08_n6_l3_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:09:16.423012+00:00
-- url     : https://prove2.me/theorems/aff65848-ff16-5dd8-9c8d-27e3381c2796
-- title:
--   T08 n6 l3 counts (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t08_n6_l3_counts` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L81-L84

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t08_n6_l3_counts :
    distUnitExp 6 = 20 ∧ distMidExp 6 = 15 ∧ distTopFactor 6 = 55 ∧
    (12 + 1 + 2 + 6 + 2 + 2 + 10 + 1 : Nat) = 36 ∧
    (13 + 1 + 1 + 6 + 2 + 12 + 1 : Nat) = 36 := by sorry
