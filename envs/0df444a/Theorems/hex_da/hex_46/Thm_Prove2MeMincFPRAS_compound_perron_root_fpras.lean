-- Prove2me | Theorems.hex_da.hex_46.Thm_Prove2MeMincFPRAS_compound_perron_root_fpras
-- name    : Prove2MeMincFPRAS.compound_perron_root_fpras
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:01.877831+00:00
-- url     : https://prove2.me/theorems/da4669d0-4055-5f47-955f-b1154166c22e
-- title:
--   Uniform approximation with exact zero detection
-- statement:
--   There is one randomized Turing machine for all entrywise nonnegative rational square matrices and all degrees from zero through the matrix order. For each rational relative tolerance and failure probability strictly between zero and one, it outputs a nonnegative rational within the prescribed relative error with at least the prescribed success probability. Its worst-case bit time is polynomial in the binary input length and reciprocal tolerance. The logarithm of inverse failure probability is already bounded by the binary input length. Zero radius always yields zero output, and a deterministic polynomial-time algorithm decides zero radius exactly. [Problem 18](https://yair-lavi.com/mincs-list/problem-18/index.html) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/perron-root-permanental-compounds/proof.md) · [Independent proof and complexity review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/perron-root-permanental-compounds/review-inequalities.md)
-- source:
--   Henryk Minc, Permanental compounds and permanents of (0,1)-circulants (1987), Problem 18; Solved Conjectures approximation theorem, https://yair-lavi.com/mincs-list/problem-18/index.html

import Definitions.hex_4e.hex_dd.Def_Prove2MeMincFPRAS

open Prove2MeMincFPRAS

theorem Prove2MeMincFPRAS.compound_perron_root_fpras :
    ∃ (budget : Polynomial ℕ) (algorithm : SamplingInput × List Bool → ℚ)
      (zeroDetector : CompoundInput → Bool),
      Nonempty (Turing.TM2ComputableInPolyTime encodeSeeded encodeRat algorithm) ∧
      Nonempty (Turing.TM2ComputableInPolyTime encodeCompound (fun b => [b]) zeroDetector) ∧
      (∀ input : CompoundInput, Nonnegative input →
        (zeroDetector input = true ↔ radius input = 0)) ∧
      ∀ input : SamplingInput, Nonnegative input.compound →
        (∀ seed, 0 ≤ estimate algorithm budget input seed) ∧
        (radius input.compound = 0 → ∀ seed, estimate algorithm budget input seed = 0) ∧
        (1 - input.failure.val) * (2 : ℚ) ^ seedSize budget input ≤
          (goodSeeds algorithm budget input : ℚ) := by sorry
