-- Prove2me | Theorems.hex_9d.hex_ca.Thm_DynPrincipalAgent_HJB_brownian_max_tail
-- name    : DynPrincipalAgent.HJB.brownian_max_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:48:04.29749+00:00
-- url     : https://prove2.me/theorems/9dca80fa-197c-510f-b84e-ca0adde905ab
-- title:
--   Maximal tail of Brownian motion: $P(\sup_{[t,t+\delta]}(X_s-X_t)\ge c)\le 2\delta/c^2$
-- statement:
--   Let $X$ be a real Brownian motion with continuous paths on a probability space $(\Omega,P)$. For every $t\ge0$, $\delta>0$ and $c>0$,
--   $$
--   P\Big(\exists s\in[t,t+\delta]:\ X_s-X_t\ge c\Big)\le\frac{2\delta}{c^2}.
--   $$
--
--   The bound follows from the reflection principle, $P(\sup_{s\le\delta}W_s\ge c)=2P(W_\delta\ge c)$ for the shifted Brownian motion $W_s=X_{t+s}-X_t$, together with Chebyshev's inequality $P(W_\delta\ge c)\le\delta/c^2$. It is the maximal estimate needed to control the probability that the agent's utility in the proof of Lemma 4.7 reaches the upper barrier within a short time.
--
--   **Formalization Note** The event is not assumed measurable; the bound is on its outer measure.
-- source:
--   Reflection principle for Brownian motion (P(sup_{s≤δ} W_s ≥ c) = 2P(W_δ ≥ c)) and Chebyshev's inequality; used for J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Lemma 4.7, pp. 42-43.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem brownian_max_tail {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    P {ω | ∃ s ∈ Icc t (t + δ), c ≤ X s ω - X t ω} ≤ ENNReal.ofReal (2 * δ / c ^ 2) := by sorry
end DynPrincipalAgent.HJB
