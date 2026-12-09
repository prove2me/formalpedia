-- Prove2me | Theorems.hex_4e.hex_00.Thm_GeneralizedPetersenSNFCore_t01_cyclotomic_adj_factor
-- name    : GeneralizedPetersenSNFCore.t01_cyclotomic_adj_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:58:52.436607+00:00
-- url     : https://prove2.me/theorems/4e0079e7-a413-5ac5-8e79-928d24f336c4
-- title:
--   T01 cyclotomic adj factor (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t01_cyclotomic_adj_factor` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L13-L16

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t01_cyclotomic_adj_factor (x : Int) :
    (x^2 + x + 1) * (x^4 - x^3 + x^2 - x + 1) = x^6 + x^4 - x^3 + x^2 + 1 := by sorry
