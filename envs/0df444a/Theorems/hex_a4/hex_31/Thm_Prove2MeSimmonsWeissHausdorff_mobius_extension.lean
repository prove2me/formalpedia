-- Prove2me | Theorems.hex_a4.hex_31.Thm_Prove2MeSimmonsWeissHausdorff_mobius_extension
-- name    : Prove2MeSimmonsWeissHausdorff.mobius_extension
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:45:12.682506+00:00
-- url     : https://prove2.me/theorems/a43157c6-8311-53e0-becd-edde1926ea64
-- title:
--   The same nullity for non-projectively-rational maps
-- statement:
--   For each N≥2, the same critical-dimensional Hausdorff nullity holds after applying any invertible real fractional-linear map that cannot be represented by a rational matrix up to a common nonzero real factor. The pole is removed. [Original source](https://eprints.whiterose.ac.uk/id/eprint/145241/1/BQ_and_BA.pdf#page=33) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simmons-weiss-hausdorff/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/simmons-weiss-hausdorff/AUDIT.md)
-- source:
--   Simmons and Weiss, Random walks on homogeneous spaces and Diophantine approximation on fractals, Example 9.2, https://eprints.whiterose.ac.uk/id/eprint/145241/1/BQ_and_BA.pdf#page=33

import Definitions.hex_4a.hex_ed.Def_Prove2MeSimmonsWeissHausdorff

open Prove2MeSimmonsWeissHausdorff

open scoped BigOperators

theorem Prove2MeSimmonsWeissHausdorff.mobius_extension (N : ℕ) (_hN : 2 ≤ N) (a b c d : ℝ) (_h : a*d-b*c ≠ 0)
    (_hr : ¬ ProjectivelyRational a b c d) :
    (MeasureTheory.Measure.hausdorffMeasure (dimH (digitSet N)).toReal)
      (((fun x : ℝ => (a*x+b)/(c*x+d)) ''
        {x : ℝ | x ∈ digitSet N ∧ c*x+d ≠ 0}) ∩ badlyApproximable) = 0 := by sorry
