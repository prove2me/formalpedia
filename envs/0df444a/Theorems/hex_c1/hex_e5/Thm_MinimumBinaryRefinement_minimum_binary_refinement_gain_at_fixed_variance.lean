-- Prove2me | Theorems.hex_c1.hex_e5.Thm_MinimumBinaryRefinement_minimum_binary_refinement_gain_at_fixed_variance
-- name    : MinimumBinaryRefinement.minimum_binary_refinement_gain_at_fixed_variance
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:22:20.793788+00:00
-- url     : https://prove2.me/theorems/c1e5e75b-4296-560b-9909-a28d311e5c75
-- title:
--   Exact minimum binary-refinement gain at fixed variance
-- statement:
--   Let μ be any probability measure on ℝ supported almost everywhere on [0,1], with mean q and variance v, and suppose at least one such measure exists. Define the expected binary Bayes accuracy after refinement to be ∫ max(x,1−x) dμ, the coarse accuracy to be max(q,1−q), and the gain to be their difference. Then every such measure has gain at least max(0, 2((|q−1/2|)^2+v)−|q−1/2|), and there exists an admissible probability measure attaining equality. This is a statement about arbitrary probability measures, not only finite samples; attainment is part of the conclusion.
-- source:
--   TradeCatLabs research event S01:v2:20261129T060115Z:01 (P06v220261129T055945Z01-S01v220261129T060115Z01.jsonl, line 2); Git revision 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_82.hex_0a.Def_T69S01Refinement

theorem MinimumBinaryRefinement.minimum_binary_refinement_gain_at_fixed_variance (q v : ℝ) (hFeasible : ∃ μ : MeasureTheory.Measure ℝ, MinimumBinaryRefinement.Admissible μ q v) : ∃ μstar : MeasureTheory.Measure ℝ, MinimumBinaryRefinement.Admissible μstar q v ∧ (∀ μ : MeasureTheory.Measure ℝ, MinimumBinaryRefinement.Admissible μ q v → max 0 (2 * ((|q - 1 / 2|)^2 + v) - |q - 1 / 2|) ≤ MinimumBinaryRefinement.binaryGain μ q) ∧ MinimumBinaryRefinement.binaryGain μstar q = max 0 (2 * ((|q - 1 / 2|)^2 + v) - |q - 1 / 2|) := by sorry
