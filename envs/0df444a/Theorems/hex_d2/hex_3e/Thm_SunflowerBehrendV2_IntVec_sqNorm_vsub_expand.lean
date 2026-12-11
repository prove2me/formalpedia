-- Prove2me | Theorems.hex_d2.hex_3e.Thm_SunflowerBehrendV2_IntVec_sqNorm_vsub_expand
-- name    : SunflowerBehrendV2.IntVec.sqNorm_vsub_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:48:39.857862+00:00
-- url     : https://prove2.me/theorems/d23eaadf-dc66-59e8-b61a-3f33fc9abc83
-- title:
--   Sq Norm vsub expand (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.IntVec.sqNorm_vsub_expand` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L176-L188

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.IntVec.sqNorm_vsub_expand {m : Nat} (x y : IntVec m) :
    sqNorm (vsub x y) = sqNorm x - 2 * dot x y + sqNorm y := by sorry
