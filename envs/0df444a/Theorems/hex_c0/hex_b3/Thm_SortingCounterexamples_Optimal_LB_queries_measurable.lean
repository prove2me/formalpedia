-- Prove2me | Theorems.hex_c0.hex_b3.Thm_SortingCounterexamples_Optimal_LB_queries_measurable
-- name    : SortingCounterexamples.Optimal.LB.queries_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:28.643407+00:00
-- url     : https://prove2.me/theorems/c0b3cd9b-04a0-50ce-8f17-c18fb05a7108
-- title:
--   The query count of a randomized learner is a random variable
-- statement:
--   Let $(L_\omega)_{\omega\in\Omega}$ be a randomized learner, i.e. for every history $h$ and ranking $\pi$ the event $\{\omega: L_\omega(h)=\pi\}$ is measurable. Then for every fixed oracle $O$ the query count
--   $$\omega\ \longmapsto\ Q(L_\omega,O)\in\{1,2,\dots\}\cup\{\infty\}$$
--   is a measurable function of the seed. This makes the expected query count $\mathbb E[Q]$ in Theorem 4.5 a genuine expectation and allows exchanging finite averages over targets with the expectation over the seed.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Section 4.2 (expectations over the learner's randomness in the proof of Theorem 4.5)

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- For a randomized learner (decisions measurable in the seed) and a fixed oracle, the number
of queries is a measurable function of the seed. -/
theorem LB.queries_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (L : Ω → DetLearner n)
    (hL : IsRandomizedLearner L) (O : Oracle n) :
    Measurable (fun ω => ((queries (L ω) O : ℕ∞) : ℝ≥0∞)) := by sorry

end SortingCounterexamples.Optimal
