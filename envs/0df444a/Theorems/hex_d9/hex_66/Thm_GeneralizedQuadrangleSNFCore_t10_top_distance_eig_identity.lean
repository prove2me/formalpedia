-- Prove2me | Theorems.hex_d9.hex_66.Thm_GeneralizedQuadrangleSNFCore_t10_top_distance_eig_identity
-- name    : GeneralizedQuadrangleSNFCore.t10_top_distance_eig_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:44:42.624487+00:00
-- url     : https://prove2.me/theorems/d96648d5-476c-5cbd-b71e-9068f9ca54a2
-- title:
--   T10 top distance eig identity (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t10_top_distance_eig_identity` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L99-L107

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t10_top_distance_eig_identity (s t : Nat) :
    2 * gqOrder s t - 2 - gqDeg s t = gqTopDistDiag s t := by sorry
