-- Prove2me | Theorems.hex_7c.hex_b7.Thm_Prove2MeSimmonsWeissHausdorff_irrational_translation
-- name    : Prove2MeSimmonsWeissHausdorff.irrational_translation
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:43:39.875551+00:00
-- url     : https://prove2.me/theorems/7cb7e16e-fd6b-533a-8536-dfe865723473
-- title:
--   The natural Hausdorff measure in every irrational translate
-- statement:
--   For each N≥2, let K be the set of real infinite continued fractions with leading term zero and every subsequent digit between one and N. For every irrational θ, the intersection of K+θ with the badly approximable reals has Hausdorff measure zero in dimension dimH K. [Original source](https://eprints.whiterose.ac.uk/id/eprint/145241/1/BQ_and_BA.pdf#page=33) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simmons-weiss-hausdorff/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simmons-weiss-hausdorff/AUDIT.md)
-- source:
--   Simmons and Weiss, Random walks on homogeneous spaces and Diophantine approximation on fractals, Example 9.2, https://eprints.whiterose.ac.uk/id/eprint/145241/1/BQ_and_BA.pdf#page=33

import Definitions.hex_4a.hex_ed.Def_Prove2MeSimmonsWeissHausdorff

open Prove2MeSimmonsWeissHausdorff

open scoped BigOperators

theorem Prove2MeSimmonsWeissHausdorff.irrational_translation (N : ℕ) (_hN : 2 ≤ N) (θ : ℝ) (_hθ : Irrational θ) :
    (MeasureTheory.Measure.hausdorffMeasure (dimH (digitSet N)).toReal)
      (((fun x : ℝ => x+θ) '' digitSet N) ∩ badlyApproximable) = 0 := by sorry
