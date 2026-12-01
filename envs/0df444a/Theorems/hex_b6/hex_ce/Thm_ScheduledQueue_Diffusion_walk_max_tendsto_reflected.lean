-- Prove2me | Theorems.hex_b6.hex_ce.Thm_ScheduledQueue_Diffusion_walk_max_tendsto_reflected
-- name    : ScheduledQueue.Diffusion.walk_max_tendsto_reflected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:37:11.768851+00:00
-- url     : https://prove2.me/theorems/b6ce4258-1b0e-52a2-8b83-d12fd079f13b
-- title:
--   Random-walk maximum: $n^{-1/2}\max_{m\le n}S_m\Rightarrow\sigma X(1)$ (reflected Brownian motion at time 1)
-- statement:
--   Let $X_0,X_1,X_2,\dots$ be independent, identically distributed real random variables with $\mathbb E X_0=0$ and $\mathbb E X_0^2<\infty$, and write $\sigma^2=\operatorname{Var}X_0$ and $S_m=X_0+\dots+X_{m-1}$ (so $S_0=0$). Let $B$ be a standard Brownian motion on some probability space and let
--   $$X(1)=B(1)-\inf_{0\le u\le 1}B(u)$$
--   be the value at time $1$ of the reflected Brownian motion with zero drift, unit volatility and $X(0)=0$. Then, as $n\to\infty$,
--   $$\frac{1}{\sqrt n}\max_{0\le m\le n}S_m\;\Longrightarrow\;\sigma\,X(1).$$
--
--   This is the invariance-principle ingredient of the last step of the proof of Corollary 1 of Araman and Glynn: the running maximum of the centred service-time random walk, on the diffusion scale, has the law of $\sigma$ times reflected Brownian motion at time $1$. It combines the Erdős–Kac/Donsker limit for the maximum of a random walk with Lévy's identity $\sup_{u\le 1}B(u)\overset{d}{=}B(1)-\inf_{u\le1}B(u)$. The degenerate case $\sigma=0$ is included (the limit is then $0$).
--
--   **Formalization Note** The Brownian motion is Mathlib's `IsBrownianReal` (Gaussian finite-dimensional laws, almost surely continuous paths) on an arbitrary probability space, and $X(1)$ is `reflectedAtOne B`. Convergence in distribution is `TendstoInDistribution`; the maximum is a `Finset.sup'` over $0\le m\le n$, and $n^{-1/2}$ is `(Real.sqrt n)⁻¹` (which is $0$ at $n=0$, irrelevant for the limit).
-- source:
--   Araman and Glynn, Stability of a Queue Fed by Scheduled Traffic at Critical Loading, arXiv:2212.04164v1, p. 5, proof of Corollary 1 (the step '⇒ (σ/√h) X(1)'); the walk-maximum limit is Durrett, Probability: Theory and Examples (5th ed.), Example 8.1.6 / Theorem 8.1.4 (Donsker), with the limit identified through Lévy's identity for Brownian motion.

import Mathlib
import Definitions.hex_22.hex_55.Def_ScheduledQueue_Diffusion_Setting

namespace ScheduledQueue.Diffusion

open MeasureTheory ProbabilityTheory Set Filter Topology NNReal

theorem walk_max_tendsto_reflected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') :
    TendstoInDistribution
      (fun n : ℕ => fun ω => (Real.sqrt n)⁻¹ *
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun m => ∑ k ∈ Finset.range m, X k ω))
      atTop (fun ω' => Real.sqrt (variance (X 0) P) * reflectedAtOne B ω') (fun _ => P) P' := by sorry

end ScheduledQueue.Diffusion
