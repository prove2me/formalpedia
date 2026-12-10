-- Prove2me | Theorems.hex_d3.hex_d6.Thm_LatinSquareMOLSSNFCore_t15_srg_complement_dim
-- name    : LatinSquareMOLSSNFCore.t15_srg_complement_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:10:08.969184+00:00
-- url     : https://prove2.me/theorems/d3d68e99-8b02-5863-8d6c-8bd69fc3d618
-- title:
--   T15 srg complement dim (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t15_srg_complement_dim` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L129-L146

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t15_srg_complement_dim (n : Nat) (hn : 3 ≤ n) :
    n * n - netRank n = distUnitExp n := by sorry
