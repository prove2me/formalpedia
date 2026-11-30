-- Prove2me | Theorems.hex_8c.hex_80.Thm_SortingCounterexamples_Optimal_LB_nlogn_bound
-- name    : SortingCounterexamples.Optimal.LB.nlogn_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:34.2283+00:00
-- url     : https://prove2.me/theorems/8c80c926-190d-5347-bce6-b84b254ea126
-- title:
--   Randomized learners need $\Omega(n\log n)$ expected queries even without lies
-- statement:
--   For every $n\ge2$ and every randomized proper learner $(L_\omega)_{\omega\in\Omega}$ on a probability space $(\Omega,\mu)$ there are a fixed target ranking $\sigma$ and an oracle $O$ that never returns an untruthful counterexample (against any sequence of queries) such that
--   $$\mathbb E_{\omega\sim\mu}\bigl[Q(L_\omega,O)\bigr]\ \ge\ \frac{n\log n}{16}.$$
--
--   This is the $\Omega(n\log n)$ term of Theorem 4.5 of the source, obtained from a random branch of a balanced comparison tree whose root-to-leaf paths have length $\Omega(n\log n)$.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 4.5, first part of the proof ($\Omega(n\log n)$ term)

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- The `Ω(n log n)` term of Theorem 4.5: for every randomized learner there is a fixed target
and a truthful oracle (no lies) forcing at least `n log n / 16` expected queries. -/
theorem LB.nlogn_bound : ∀ n : ℕ, 2 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (L : Ω → DetLearner n), IsRandomizedLearner L →
      ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ 0 ∧
        ENNReal.ofReal (n * Real.log n / 16) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ := by sorry

end SortingCounterexamples.Optimal
