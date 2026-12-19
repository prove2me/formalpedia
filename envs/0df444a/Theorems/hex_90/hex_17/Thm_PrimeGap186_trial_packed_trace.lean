-- Prove2me | Theorems.hex_90.hex_17.Thm_PrimeGap186_trial_packed_trace
-- name    : PrimeGap186.trial_packed_trace
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:56:14.146145+00:00
-- url     : https://prove2.me/theorems/9017d744-f908-52e6-a791-6e79d586a905
-- title:
--   Outward rounding throughout a sequence of packed convolutions
-- statement:
--   For a finite sequence of nonnegative weighted convolution operations, each using only earlier rows, suppose the initial rows enclose the scaled real inputs and both integer masses at every operation fit below the packing base. If the integer rows follow packed multiplication with floor and ceiling rescaling and the real rows follow exact convolution, the enclosure holds at every retained index of every row.
-- source:
--   Logarithmic moment bounds for the prime gap 186 mission. https://prove2.me/theorems/df8870c2-23d3-5e2b-a33e-f2dc242baf31 . Uses the trial normalization of OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open Set

namespace PrimeGap186

theorem trial_packed_trace (N K M B S : ℕ) (hS : 0 < S)
    (m : ℕ → ℕ) (w u v : (k : ℕ) → Fin (m k) → ℕ)
    (L U : ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℝ) :
    let mass := fun (k : ℕ) (A : ℕ → ℕ → ℕ) =>
      ∑ e, w k e * (∑ i ∈ Finset.range N, A (u k e) i) * (∑ j ∈ Finset.range N, A (v k e) j)
    let pack := fun a : ℕ → ℕ => ∑ i ∈ Finset.range N, a i * B^i
    let out := fun k (A : ℕ → ℕ → ℕ) (r : ℕ) =>
      (∑ e, w k e * pack (A (u k e)) * pack (A (v k e))) / B^r % B
    let ok := fun k r => (L k r:ℝ) ≤ S*X k r ∧ (S:ℝ)*X k r ≤ U k r
    (∀ k < K, ∀ r < N, ok k r) →
    (∀ k, K ≤ k → k < M → ∀ e, u k e < k ∧ v k e < k) →
    (∀ k, K ≤ k → k < M → mass k L < B ∧ mass k U < B) →
    (∀ k, K ≤ k → k < M → ∀ r < N,
      L k r = out k L r / S ∧ U k r = (out k U r + S - 1)/S ∧
      X k r = ∑ e, (w k e:ℝ) * ∑ i ∈ Finset.range (r+1), X (u k e) i * X (v k e) (r-i)) →
    ∀ k < M, ∀ r < N, ok k r := by sorry

end PrimeGap186
