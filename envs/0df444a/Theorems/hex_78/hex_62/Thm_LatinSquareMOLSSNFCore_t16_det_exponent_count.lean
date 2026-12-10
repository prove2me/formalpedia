-- Prove2me | Theorems.hex_78.hex_62.Thm_LatinSquareMOLSSNFCore_t16_det_exponent_count
-- name    : LatinSquareMOLSSNFCore.t16_det_exponent_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:10:15.083487+00:00
-- url     : https://prove2.me/theorems/78621254-afd2-58f6-a648-bd0a308d7dc0
-- title:
--   T16 det exponent count (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t16_det_exponent_count` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L148-L151

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t16_det_exponent_count (n : Nat) (hn : 2 ≤ n) :
    distMidExp n + 1 = netRank n := by sorry
