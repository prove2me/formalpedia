-- Prove2me | Theorems.hex_d2.hex_7d.Thm_MultiAccessLogspace_Halting_theorem_4_1_timer_bound
-- name    : MultiAccessLogspace.Halting.theorem_4_1_timer_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:59:59.108212+00:00
-- url     : https://prove2.me/theorems/d27dd755-c1d3-4960-8d1c-2cdc04f90b28
-- title:
--   Theorem 4.1 timer: $\Pr[N<2^{3n}]\le 3\cdot 2^{-n}$
-- statement:
--   This is the bound on the timer's bad event in the proof of Theorem 4.1 (the MAJSAT algorithm).
--
--   Let $n\ge1$ and let $H_1,\dots,H_{2^{3n}}$ be independent, identically distributed random variables with values in $\mathbb N\cup\{\infty\}$ such that $\Pr[H_j=h]=2^{-h}$ for $1\le h\le 4n$. For example, $H_j$ is the location of the first $1$ in a block $Y^{(j)}$ of $4n$ fair bits. Then
--
--   $$
--   \Pr\bigl[(H_1,\dots,H_{2^{3n}})\text{ is not a }(4n,4n)\text{-hyporuler}\bigr]\ \le\ 2^{3n}\bigl(2^{-4n}+2^{-(4n-1)}\bigr)=3\cdot 2^{-n}.
--   $$
--
--   In the source, $N$ is the first index at which $(H_1,\dots,H_N)$ is not a $(4n,4n)$-hyporuler, and the algorithm averages over $N$ samples. This estimate shows that $\Pr[N<2^{3n}]=o(1)$, so with high probability there are enough samples for Hoeffding's inequality.
--
--   **Formalization Note** Hyporulers are `IsHyporulerENat b d` from the mission's rulers definitions (here $b=d=4n$); the estimate is the instance $N=2^{3n}$ of Lemma 3.4, and the source's $o(1)$ is made explicit as $3\cdot2^{-n}$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 4, proof of Theorem 4.1, 'Correctness' (PDF p. 8): "By Lemma 3.4, we have Pr[N < 2^{3n}] ≤ 2^{3n}·(2^{−4n} + 2^{−(4n−1)}) = o(1)"

import Mathlib
import Definitions.hex_e3.hex_72.Def_MultiAccessLogspace_Halting_Rulers

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MultiAccessLogspace.Halting

theorem theorem_4_1_timer_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (H : Fin (2 ^ (3 * n)) → Ω → ℕ∞)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ 4 * n → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ IsHyporulerENat (4 * n) (4 * n)
      (List.ofFn fun i => H i ω)} ≤ 3 * (2 : ℝ≥0∞)⁻¹ ^ n := by sorry

end MultiAccessLogspace.Halting
