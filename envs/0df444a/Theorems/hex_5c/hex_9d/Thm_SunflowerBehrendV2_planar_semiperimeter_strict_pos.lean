-- Prove2me | Theorems.hex_5c.hex_9d.Thm_SunflowerBehrendV2_planar_semiperimeter_strict_pos
-- name    : SunflowerBehrendV2.planar_semiperimeter_strict_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:50:37.203635+00:00
-- url     : https://prove2.me/theorems/5c9d8621-91b5-5d53-91c1-ca6171ccc014
-- title:
--   Planar semiperimeter strict pos: Theorem 4.2 (Exact Planar Semiperimeter Surplus & Strict Triangle Deficit Law):
-- statement:
--   Theorem 4.2 (Exact Planar Semiperimeter Surplus & Strict Triangle Deficit Law):
--       For any strictly non-degenerate integer triple (a, b, c) satisfying the triangle
--       inequality a + b > c, b + c > a, c + a > b, let 2s = a + b + c. Then:
--         (a) Each semiperimeter excess (2s - 2a), (2s - 2b), (2s - 2c) is strictly positive,
--         (b) Exact Heron-form product identity:
--             (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) > 0, and
--         (c) Strict surplus under subdividing edge c into c1 + c2 with extra path e1 + e2 > c:
--             (a + b + e1 + e2) - (a + b + c) = (e1 + e2) - c > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SunflowerBehrendV2.planar_semiperimeter_strict_pos` from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L1122-L1137

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.planar_semiperimeter_strict_pos (a b c : Nat)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by sorry
