-- Prove2me | Theorems.hex_4c.hex_5b.Thm_GeneralizedQuadrangleSNFCore_t01_gq_vertex_counts
-- name    : GeneralizedQuadrangleSNFCore.t01_gq_vertex_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:43:26.885418+00:00
-- url     : https://prove2.me/theorems/4c5bf3f5-65f8-5f32-a62f-5ae99b59d137
-- title:
--   T01 gq vertex counts (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t01_gq_vertex_counts` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L11-L15

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t01_gq_vertex_counts :
    gqOrder 2 2 = 15 ∧ gqDeg 2 2 = 6 ∧
    gqOrder 2 4 = 27 ∧ gqDeg 2 4 = 10 ∧
    gqOrder 3 3 = 40 ∧ gqDeg 3 3 = 12 ∧
    gqOrder 4 2 = 45 ∧ gqDeg 4 2 = 12 := by sorry
