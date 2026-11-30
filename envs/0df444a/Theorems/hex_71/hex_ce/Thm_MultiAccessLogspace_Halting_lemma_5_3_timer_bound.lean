-- Prove2me | Theorems.hex_71.hex_ce.Thm_MultiAccessLogspace_Halting_lemma_5_3_timer_bound
-- name    : MultiAccessLogspace.Halting.lemma_5_3_timer_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:53:16.19671+00:00
-- url     : https://prove2.me/theorems/71ce1459-7444-5e7a-ba2c-efe9710666ce
-- title:
--   Lemma 5.3 timer: $\Pr[N\le 2^{n^c}]\le 1/8$
-- statement:
--   This is the bound on the timer's bad event in the proof of Lemma 5.3.
--
--   Let $m=n^c$ and let $H_1,\dots,H_{2^m}$ be independent, identically distributed random variables with values in $\mathbb N\cup\{\infty\}$ such that $\Pr[H_i=h]=2^{-h}$ for $1\le h\le m+4$ (e.g. $H_i$ is the position of the first $1$ in a block of $m+4$ fair bits). Then
--
--   $$
--   \Pr\bigl[(H_1,\dots,H_{2^m})\text{ is not an }(m+4,\,m+5)\text{-hyporuler}\bigr]\ \le\ 2^{m}\bigl(2^{-(m+4)}+2^{-(m+4)}\bigr)=\frac18 .
--   $$
--
--   In the source, $N$ is the first index at which $(H_1,\dots,H_N)$ stops being an $(n^c+4,n^c+5)$-hyporuler, and the bad event $N\le 2^{n^c}$ is that the first $2^{n^c}$ values do not form a hyporuler. The algorithm restricts the simulated machine to random-head positions below $N$. This estimate shows that, with probability at least $7/8$, the restriction does not cut off the $2^{n^c}$ cells the simulated machine needs.
--
--   **Formalization Note** Hyporulers are `IsHyporulerENat b d` from the mission's rulers definitions (argument order: $b=m+5$, then $d=m+4$); the estimate is an instance of Lemma 3.4 with $N=2^m$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 5.3, proof of Lemma 5.3, 'Correctness' (PDF p. 13): "We might have N ≤ 2^{n^c}. By Lemma 3.4, the probability of this bad event is at most 2^{n^c}·(2^{−(n^c+4)} + 2^{−(n^c+4)}) ≤ 1/8"

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem lemma_5_3_timer_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (H : Fin (2 ^ m) → Ω → ℕ∞)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ m + 4 → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ IsHyporulerENat (m + 5) (m + 4) (List.ofFn fun i => H i ω)} ≤ 1 / 8 := by sorry

end MultiAccessLogspace.Halting
