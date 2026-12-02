-- Prove2me | Theorems.hex_c6.hex_32.Thm_GIGnBounds_Tail_pooled_increment_stationary
-- name    : GIGnBounds.Tail.pooled_increment_stationary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:01.981128+00:00
-- url     : https://prove2.me/theorems/c6326922-9178-5857-8442-7b2c10776c09
-- title:
--   Stationary increments of pooled equilibrium renewal processes
-- statement:
--   Let $\{\mathcal N_{e,i},1\le i\le n\}$ be mutually independent equilibrium renewal processes whose renewal intervals are distributed as a nonnegative random variable $S$ with $0<\mathbb E[S]<\infty$: the first interval of each process has the equilibrium law $R(S)$, $\mathbb P(R(S)>y)=\frac1{\mathbb E[S]}\int_y^\infty\mathbb P(S>z)\,dz$, and the later intervals are distributed as $S$. Let $N_{e,i}(t)$ be the number of renewals of $\mathcal N_{e,i}$ in $[0,t]$.
--
--   The pooled process has stationary increments: for every $a\ge0$ and $\tau\ge0$, the increment
--   $$\sum_{i=1}^n\big(N_{e,i}(a+\tau)-N_{e,i}(a)\big)$$
--   has the same distribution as $\sum_{i=1}^nN_{e,i}(\tau)$. Equivalently, for every measurable $g:\mathbb R\to[0,\infty]$,
--   $$\mathbb E\Big[g\Big(\sum_{i=1}^n\big(N_{e,i}(a+\tau)-N_{e,i}(a)\big)\Big)\Big]=\mathbb E\Big[g\Big(\sum_{i=1}^nN_{e,i}(\tau)\Big)\Big].$$
--
--   This is the classical stationarity of equilibrium (stationary) renewal processes: the residual time to the next renewal at any fixed time $a$ again has the equilibrium law and is independent of the later renewal intervals. The paper uses it in the proofs of Lemmas 12 and 13 (pp. 68–69, "centered and stationary", "stationary increments") to reduce moments of increments over $[a,a+\tau]$ to the moment conditions at time $\tau$.
--
--   **Formalization Note** The processes are given by a `ServiceFamily`; the counts are cast to real numbers before subtracting, and the statement is phrased through lower Lebesgue integrals of an arbitrary measurable $g$.
-- source:
--   Y. Li and D. A. Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, https://arxiv.org/abs/1706.04628v3, supplemental appendix §8.11.2–8.11.3, pp. 68–69 (stationarity of increments of the pooled equilibrium renewal process, used in the proofs of Lemmas 12 and 13); see also p. 7 for the equilibrium distribution

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem pooled_increment_stationary (n : ℕ) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g (∑ i, ((F.Ne i ω (a + τ) : ℝ) - (F.Ne i ω a : ℝ))) ∂P =
      ∫⁻ ω, g (∑ i, (F.Ne i ω τ : ℝ)) ∂P := by sorry

end GIGnBounds.Tail
