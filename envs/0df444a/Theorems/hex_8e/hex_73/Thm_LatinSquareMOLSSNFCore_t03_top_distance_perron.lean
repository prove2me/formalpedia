-- Prove2me | Theorems.hex_8e.hex_73.Thm_LatinSquareMOLSSNFCore_t03_top_distance_perron
-- name    : LatinSquareMOLSSNFCore.t03_top_distance_perron
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:08:33.307653+00:00
-- url     : https://prove2.me/theorems/8e738d93-7f81-5e04-b168-3954b903a728
-- title:
--   T03 top distance perron (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t03_top_distance_perron` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L44-L58

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t03_top_distance_perron (n : Nat) (hn : 2 ≤ n) :
    2 * (n * n) - 2 - 3 * (n - 1) = distTopFactor n := by sorry
