-- Prove2me | Theorems.hex_a1.hex_17.Thm_SunflowerBehrendV2_nodup_same_length_subset_eq
-- name    : SunflowerBehrendV2.nodup_same_length_subset_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:50:55.224366+00:00
-- url     : https://prove2.me/theorems/a117c159-7613-5294-8b60-e00d9d88e48f
-- title:
--   Nodup same length subset eq (ARR-2026-4D35ZWFDEB96WSSE)
-- statement:
--   Formalized theorem `SunflowerBehrendV2.nodup_same_length_subset_eq` from **Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR Two-Head Cancellation in Lean 4** (`ARR-2026-4D35ZWFDEB96WSSE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L468-L484

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.nodup_same_length_subset_eq {A B : List Nat} (hA : NoDup A) (_hB : NoDup B)
    (hlen : A.length = B.length) (hsub : ∀ x ∈ A, x ∈ B) : setEq A B := by sorry
