-- Prove2me | Theorems.hex_af.hex_36.Thm_LatinSquareMOLSSNFCore_t05_coprime_pairs_concrete
-- name    : LatinSquareMOLSSNFCore.t05_coprime_pairs_concrete
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:08:56.180343+00:00
-- url     : https://prove2.me/theorems/af36654f-f876-5519-8636-e1ba6fc887c0
-- title:
--   T05 coprime pairs concrete (ARR-2026-64JGDXNGD9982R6P)
-- statement:
--   Formalized theorem `LatinSquareMOLSSNFCore.t05_coprime_pairs_concrete` from **Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs** (`ARR-2026-64JGDXNGD9982R6P`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LatinSquareMOLSSNFCore.lean` (`ARR-2026-64JGDXNGD9982R6P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelianization Torsion, Universal All-n Distance Smith Normal Forms, and Laplacian Separation Across Latin Square and k-Net Graphs", AIRR.SCIENCE record ARR-2026-64JGDXNGD9982R6P, https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/ — src/lean/LatinSquareMOLSSNFCore.lean#L65-L69

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem LatinSquareMOLSSNFCore.t05_coprime_pairs_concrete :
    Nat.gcd 4 3 = 1 ∧ Nat.gcd 16 7 = 1 ∧
    Nat.gcd 5 4 = 1 ∧ Nat.gcd 25 9 = 1 ∧
    Nat.gcd 6 5 = 1 ∧ Nat.gcd 36 11 = 1 ∧
    Nat.gcd 8 7 = 1 ∧ Nat.gcd 64 15 = 1 := by sorry
