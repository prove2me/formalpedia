-- Prove2me | Theorems.hex_d3.hex_c0.Thm_SunflowerBehrendV2_planar_subdivision_semiperimeter_gain
-- name    : SunflowerBehrendV2.planar_subdivision_semiperimeter_gain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:50:42.774612+00:00
-- url     : https://prove2.me/theorems/d3c03d92-9dbe-5a01-904c-0947311bd394
-- title:
--   Planar subdivision semiperimeter gain (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.planar_subdivision_semiperimeter_gain` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L1139-L1143

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.planar_subdivision_semiperimeter_gain (a b c e1 e2 : Nat)
    (hgain : c < e1 + e2) :
    a + b + c < a + b + (e1 + e2) ∧
    (a + b + (e1 + e2)) - (a + b + c) = (e1 + e2) - c := by sorry
