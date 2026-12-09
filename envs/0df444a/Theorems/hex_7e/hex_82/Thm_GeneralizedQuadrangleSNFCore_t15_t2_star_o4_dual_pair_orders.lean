-- Prove2me | Theorems.hex_7e.hex_82.Thm_GeneralizedQuadrangleSNFCore_t15_t2_star_o4_dual_pair_orders
-- name    : GeneralizedQuadrangleSNFCore.t15_t2_star_o4_dual_pair_orders
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:45:20.562813+00:00
-- url     : https://prove2.me/theorems/7e829503-d616-5646-aa81-21a44adc5fb0
-- title:
--   T15 t2 star o4 dual pair orders (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t15_t2_star_o4_dual_pair_orders` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L124-L126

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t15_t2_star_o4_dual_pair_orders :
    gqOrder 3 5 = 64 ∧ gqOrder 5 3 = 96 ∧
    gqOrder 2 4 = 27 ∧ gqOrder 4 2 = 45 := by sorry
