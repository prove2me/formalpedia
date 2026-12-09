-- Prove2me | Theorems.hex_a8.hex_2b.Thm_GeneralizedQuadrangleSNFCore_t07_laplacian_gap_identity
-- name    : GeneralizedQuadrangleSNFCore.t07_laplacian_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:44:22.40679+00:00
-- url     : https://prove2.me/theorems/a82b5699-d1a4-5bf7-83eb-646d3fc6cc8f
-- title:
--   T07 laplacian gap identity (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t07_laplacian_gap_identity` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L78-L82

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t07_laplacian_gap_identity (s t : Nat) :
    (s + 1) * (t + 1) - (s * t + 1) = s + t := by sorry
