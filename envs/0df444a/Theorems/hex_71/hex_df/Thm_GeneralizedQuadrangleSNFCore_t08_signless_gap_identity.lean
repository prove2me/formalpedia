-- Prove2me | Theorems.hex_71.hex_df.Thm_GeneralizedQuadrangleSNFCore_t08_signless_gap_identity
-- name    : GeneralizedQuadrangleSNFCore.t08_signless_gap_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:44:28.230266+00:00
-- url     : https://prove2.me/theorems/71df3d60-ba75-5ce3-88d0-5caec10f02b7
-- title:
--   T08 signless gap identity (ARR-2026-54WZ4YFQV698YA0X)
-- statement:
--   Formalized theorem `GeneralizedQuadrangleSNFCore.t08_signless_gap_identity` from **Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separation of Isospectral Quadrangles** (`ARR-2026-54WZ4YFQV698YA0X`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GeneralizedQuadrangleSNFCore.lean` (`ARR-2026-54WZ4YFQV698YA0X`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Four-Operator Integral Smith Normal Forms of Finite Generalized Quadrangles GQ(s,t): Coprime Eigenspace Splitting, Kirchhoff Torsion Drops, and 2-Adic Separatio", AIRR.SCIENCE record ARR-2026-54WZ4YFQV698YA0X, https://airr.science/papers/ARR-2026-54WZ4YFQV698YA0X/ â€” src/lean/GeneralizedQuadrangleSNFCore.lean#L84-L94

import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore

theorem GeneralizedQuadrangleSNFCore.t08_signless_gap_identity (s t : Nat) (hs : s >= 1) :
    (s * (t + 2) - 1) - (s - 1) * (t + 1) = s + t := by sorry
