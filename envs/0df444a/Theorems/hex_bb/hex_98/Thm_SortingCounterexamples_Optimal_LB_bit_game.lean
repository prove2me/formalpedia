-- Prove2me | Theorems.hex_bb.hex_98.Thm_SortingCounterexamples_Optimal_LB_bit_game
-- name    : SortingCounterexamples.Optimal.LB.bit_game
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:36.257533+00:00
-- url     : https://prove2.me/theorems/bb9862e3-9b2b-4680-8328-b3c50e944239
-- title:
--   Revealing a random branch of a depth-$D$ comparison tree costs $D/2$ queries on average
-- statement:
--   Let $D\ge0$ and index candidate targets by bit strings $b\in\{0,1\}^D$. Each query $\pi$ predicts bit $s$ through a value $g_\pi(s,b)\in\{0,1\}$ that depends only on the earlier bits $b_0,\dots,b_{s-1}$. For every $b$ let $O_b$ be an oracle such that
--
--   1. $O_b$ approves a query $\pi$ only if $\pi$ predicts every bit of $b$ correctly;
--   2. the answer of $O_b$ to $\pi$ (after any history) depends only on the bits of $b$ up to and including the first bit that $\pi$ predicts wrongly.
--
--   Then for every deterministic learner $L$, with $Q_b$ the number of queries of $L$ against $O_b$,
--   $$\frac1{2^D}\sum_{b\in\{0,1\}^D} Q_b\ \ge\ \frac D2 .$$
--
--   This is the random-branch argument in the proof of Theorem 4.5 of the source: each query uncovers in expectation at most two new bits of a uniformly random root-to-leaf branch of a comparison tree of depth $D$, so $\mathbb E[Q]\ge D/2$.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 4.5, proof of the $\Omega(n\log n)$ term (the bound $E[A_t\mid\text{history}]\le2$ and $D\le 2E[Q]$)

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- Random-branch counting lemma. Targets are indexed by bit strings `b : Fin D → Bool`. The query
`π` "predicts" bit `s` as `g π s b`, a function of the earlier bits only. The oracle for `b`
approves only queries that predict every bit correctly, and its answer depends only on the bits
up to the first wrong prediction. Then every deterministic learner needs on average at least
`D / 2` queries: `2^D · D ≤ 2 ∑_b Q_b`. -/
theorem LB.bit_game {n D : ℕ} (g : Ranking n → Fin D → (Fin D → Bool) → Bool)
    (hg : ∀ π s (b b' : Fin D → Bool), (∀ i, i < s → b i = b' i) → g π s b = g π s b')
    (O : (Fin D → Bool) → Oracle n)
    (happ : ∀ b h π, O b h π = none → ∀ s, b s = g π s b)
    (hloc : ∀ (b b' : Fin D → Bool) h π (s : Fin D), b s ≠ g π s b →
        (∀ i, i < s → b i = g π i b) → (∀ i, i ≤ s → b' i = b i) → O b' h π = O b h π)
    (L : DetLearner n) :
    (2 ^ D * D : ℝ≥0∞) ≤ 2 * ∑ b, ((queries L (O b) : ℕ∞) : ℝ≥0∞) := by sorry

end SortingCounterexamples.Optimal
