-- Prove2me | Theorems.hex_79.hex_f4.Thm_DynPrincipalAgent_HJB_lemma_4_7_small_ball
-- name    : DynPrincipalAgent.HJB.lemma_4_7_small_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:01:31.03172+00:00
-- url     : https://prove2.me/theorems/79f42865-535b-51cf-8e78-cdf7153a2675
-- title:
--   Lemma 4.7 (proof): Brownian small-ball bound $\mathbb P(\inf_{[t,t+\delta]}(B_s-B_t)>-a)\le 2a/\sqrt{2\pi\delta}$
-- statement:
--   Let $(X_s)_{s\ge0}$ be a standard real Brownian motion on a probability space $(\Omega,\mathcal F,\mathbb P)$: its finite-dimensional laws are those of Brownian motion and almost every path is continuous. Fix $t\ge0$, $\delta>0$ and $a\ge0$. Then
--   $$
--   \mathbb P\Big(X_s-X_t>-a\ \text{ for all } s\in[t,t+\delta]\Big)\ \le\ \frac{2a}{\sqrt{2\pi\delta}} .
--   $$
--   In particular $\mathbb P\big(\inf_{t\le s\le t+\delta}(X_s-X_t)>-a\big)\le 2a/\sqrt{2\pi\delta}$.
--
--   This is the small-ball estimate behind the last step of the proof of Lemma 4.7: a Brownian motion started at the barrier crosses below it by a fixed margin within time $\delta$ unless an event of probability $O(a/\sqrt\delta)$ occurs. It quantifies why the stopping time $\tau^{\theta;t,x,C_0,1}$ of the contract (4.13) is at most $t+\delta$ with high probability.
--
--   **Formalization Note** Brownian motion is Mathlib's `IsBrownianReal` (indexed by $\mathbb R_{\ge0}$). The event is written with "for all $s$", which contains the event $\{\inf>-a\}$, so the bound is slightly stronger than the infimum form.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Lemma 4.7 (Appendix, pp. 42-43), last display: "P^{θ,1}( inf_{t≤s≤t+δ} [B^{θ,1}_s − B^{θ,1}_t] > −Cδ ) ≤ C√δ". The bound 2a/√(2πδ) is the reflection-principle computation P(max_{[0,δ]} W < a) = P(|W_δ| < a) for a standard Brownian motion W.

import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_small_ball {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsBrownianReal X P) (t δ : ℝ≥0) (hδ : 0 < δ) (a : ℝ)
    (ha : 0 ≤ a) :
    P.real {ω | ∀ s ∈ Icc t (t + δ), -a < X s ω - X t ω} ≤
      2 * a / Real.sqrt (2 * Real.pi * δ) := by sorry
end DynPrincipalAgent.HJB
