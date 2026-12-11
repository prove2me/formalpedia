-- Prove2me | Theorems.hex_ae.hex_4f.Thm_SunflowerBehrendV2_filter_partition_length
-- name    : SunflowerBehrendV2.filter_partition_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:50:24.07729+00:00
-- url     : https://prove2.me/theorems/ae4fdda0-2c1d-5134-aa95-ebd2235f4b85
-- title:
--   Filter partition length: Theorem 3.2 (Exact Two-Head Inclusion-Exclusion False-Tie Cancellation on Real Candidate Lists):
-- statement:
--   Theorem 3.2 (Exact Two-Head Inclusion-Exclusion False-Tie Cancellation on Real Candidate Lists):
--       Given two finite candidate lists `I0 : List α`, `I1 : List β` with decidable true-tie predicates
--       `isTrue0 : α → Bool`, `isTrue1 : β → Bool`, define:
--         T0 = I0.filter isTrue0,   F0 = I0.filter (fun x => !isTrue0 x),
--         T1 = I1.filter isTrue1,   F1 = I1.filter (fun y => !isTrue1 y).
--       Then:
--         (a) Exact partition: |T0| + |F0| = |I0| and |T1| + |F1| = |I1|.
--         (b) Exact false-tie product cancellation:
--             |I0| * |I1| - |F0| * |F1| = |T0| * |I1| + |F0| * |T1|
--                                       = |T0| * |I1| + |I0| * |T1| - |T0| * |T1|.
--         In particular, EVERY false-tie pair in F0 × F1 cancels identically, leaving ONLY
--         pairs where at least one head is a true tie!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SunflowerBehrendV2.filter_partition_length` from `src/lean/SunflowerBehrendV2.lean` (`ARR-2026-4D35ZWFDEB96WSSE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Arbitrary-Dimension Z^m Behrend Sphere Rigidity and Shell Pigeonhole, Abbott-Hanson Sunflower-Free Supermultiplicativity over Real Set Families, and F_2^b XOR T", AIRR.SCIENCE record ARR-2026-4D35ZWFDEB96WSSE, https://airr.science/papers/ARR-2026-4D35ZWFDEB96WSSE/ (DOI: 10.5281/zenodo.24651519) — src/lean/SunflowerBehrendV2.lean#L989-L1009

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem SunflowerBehrendV2.filter_partition_length {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by sorry
