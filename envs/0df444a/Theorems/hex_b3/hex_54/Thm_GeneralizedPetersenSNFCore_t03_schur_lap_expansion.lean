-- Prove2me | Theorems.hex_b3.hex_54.Thm_GeneralizedPetersenSNFCore_t03_schur_lap_expansion
-- name    : GeneralizedPetersenSNFCore.t03_schur_lap_expansion
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:59:12.905382+00:00
-- url     : https://prove2.me/theorems/b3542dc4-0ec1-532f-8c20-17e18699a823
-- title:
--   T03 schur lap expansion (ARR-2026-2FW172CKZV9CGTVN)
-- statement:
--   Formalized theorem `GeneralizedPetersenSNFCore.t03_schur_lap_expansion` from **Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bipartite Parity Collapse** (`ARR-2026-2FW172CKZV9CGTVN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedPetersenSNFCore.lean` (`ARR-2026-2FW172CKZV9CGTVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Generalized Petersen Graphs GP(n,2) and GP(n,3): Mod-30 Phi_3 Phi_10 Resonance, Critical-Group Polynomials, and Bip", AIRR.SCIENCE record ARR-2026-2FW172CKZV9CGTVN, https://airr.science/papers/ARR-2026-2FW172CKZV9CGTVN/ â€” src/lean/GeneralizedPetersenSNFCore.lean#L24-L32

import Definitions.hex_b5.hex_5b.Def_GeneralizedPetersenSNFCore_9CGTVN

open GeneralizedPetersenSNFCore

theorem GeneralizedPetersenSNFCore.t03_schur_lap_expansion (x : Int) :
    (3 * x - x^2 - 1) * (3 * x^2 - x^4 - 1) - x^3
      = (x - 1)^2 * (x^4 - x^3 - 5 * x^2 - x + 1) := by sorry
