-- Prove2me | Theorems.hex_a0.hex_6b.Thm_MindUpload_ClippedPeakCount_attainablePeakCount
-- name    : MindUpload.ClippedPeakCount.attainablePeakCount
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-15T04:31:15.270109+00:00
-- url     : https://prove2.me/theorems/a06baec1-34a9-551b-bac5-9ec891382141
-- title:
--   Attainable peak counts in a clipped recording with one unclipped sum
-- statement:
--   The source's observation-model discussion distinguishes the underlying signal from what the calibrated instrument records. Consider an idealized recording in integer amplitude units. Every sample in a specified finite window has reached the same upper clipping rail r. An independently obtained unclipped aggregate gives the exact sum T over these same samples. At each sample i there is a previously specified cap c(i) on the underlying amplitude. An underlying peak is an amplitude at least h, where h is strictly above r.
--
--   For a proposed peak mask M, give samples inside M lower and upper bounds h and c(i); outside M give them bounds r and min(c(i), h−1). Prove that exactly k peaks are compatible with the recording if and only if there is a mask of size k contained in the window for which each interval is nonempty and T lies between the sums of its lower and upper endpoints. In particular, no integer totals between these two sums are missing for a fixed feasible mask.
--
--   For example, for caps (4,7,9), rail 3, threshold 6 and total 17, exactly one and exactly two peaks are both possible, but zero and three are not. This audits what an additional aggregate can and cannot establish about a clipped observation. It assumes no continuity, no timing or shape priors and no measurement noise beyond clipping; it neither recovers an EEG waveform nor estimates the aggregate from the censored values themselves.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

open scoped BigOperators

theorem MindUpload.ClippedPeakCount.attainablePeakCount    {ι : Type*} [DecidableEq ι] (samples : Finset ι)
    (cap : ι → ℕ) (rail threshold total peaks : ℕ)
    (hrail : rail < threshold) :
    (∃ x : ι → ℕ, (∀ i ∈ samples, rail ≤ x i ∧ x i ≤ cap i) ∧
      (∑ i ∈ samples, x i) = total ∧
      (samples.filter (fun i => threshold ≤ x i)).card = peaks) ↔
    ∃ mask : Finset ι, mask ⊆ samples ∧ mask.card = peaks ∧
      (∀ i ∈ samples,
        (if i ∈ mask then threshold else rail) ≤
        (if i ∈ mask then cap i else min (cap i) (threshold - 1))) ∧
      (∑ i ∈ samples, if i ∈ mask then threshold else rail) ≤ total ∧
      total ≤ ∑ i ∈ samples, if i ∈ mask then cap i else min (cap i) (threshold - 1) := by
  sorry
