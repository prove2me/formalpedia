-- Prove2me | Theorems.hex_d0.hex_a0.Thm_SunflowerBehrendV2_IntVec_dot_vscale_left
-- name    : SunflowerBehrendV2.IntVec.dot_vscale_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:48:27.940494+00:00
-- url     : https://prove2.me/theorems/d0a07d2e-1e59-5712-b43b-0cbd5514c328
-- title:
--   Dot vscale left (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.IntVec.dot_vscale_left` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L146-L152

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.IntVec.dot_vscale_left (c : Int) {m : Nat} (x y : IntVec m) :
    dot (vscale c x) y = c * dot x y := by sorry
