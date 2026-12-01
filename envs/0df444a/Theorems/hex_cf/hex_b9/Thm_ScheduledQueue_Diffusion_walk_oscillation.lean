-- Prove2me | Theorems.hex_cf.hex_b9.Thm_ScheduledQueue_Diffusion_walk_oscillation
-- name    : ScheduledQueue.Diffusion.walk_oscillation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:36:55.517727+00:00
-- url     : https://prove2.me/theorems/cfb9cd98-939f-5291-94ea-160fe5052103
-- title:
--   Random-walk oscillation over $o_p(n)$ windows is $o_p(\sqrt n)$
-- statement:
--   Let $X_0,X_1,X_2,\dots$ be independent, identically distributed real random variables with $\mathbb E X_0=0$ and $\mathbb E X_0^2<\infty$, and let $S_m=X_0+\dots+X_{m-1}$. Let $(n_i)$ be natural numbers with $n_i\to\infty$ along a filter, and let $K_i$ be random window lengths (on the same probability space, arbitrary dependence on the walk) with $K_i/n_i\to0$ in probability. Then for every $\varepsilon>0$
--   $$\mathbb P\Big(\exists\,a,b\le n_i:\ |b-a|\le K_i,\ |S_b-S_a|\ge\varepsilon\sqrt{n_i}\Big)\;\longrightarrow\;0 .$$
--
--   In words: on the diffusion scale, the oscillation of a finite-variance random walk over windows of length $o_p(n)$ is negligible. This is the tightness (modulus of continuity) half of Donsker's theorem, stated with random windows. In the proof of Corollary 1 of Araman and Glynn it controls the random time change $m=N(st)$: since $N(st)$ deviates from $st/h$ by only $o_p(\log t)$ (Proposition 1), replacing the time-changed walk by the walk at deterministic times costs $o_p(\sqrt t)$.
--
--   **Formalization Note** The window condition is $|b-a|\le K_i$ with $K_i$ real-valued; convergence in probability of $K_i/n_i$ is `TendstoInMeasure`. The event is described by an existential over $a,b\le n_i$ and its probability is the outer measure, so no measurability side condition is needed.
-- source:
--   Araman and Glynn, arXiv:2212.04164v1, p. 5, proof of Corollary 1 (passage from max_{s≤1} Σ_{i≤N(st)} (V_i − EV_i) to the Donsker limit, implicit); tightness of the partial-sum process in the proof of Donsker's theorem: Billingsley, Convergence of Probability Measures (2nd ed., 1999), Section 8; Durrett, Probability: Theory and Examples (5th ed.), proof of Theorem 8.1.4.

import Mathlib

namespace ScheduledQueue.Diffusion

open MeasureTheory ProbabilityTheory Set Filter Topology

theorem walk_oscillation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hL2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {ι : Type*} {l : Filter ι} (n : ι → ℕ) (hn : Tendsto n l atTop) (K : ι → Ω → ℝ)
    (hK : TendstoInMeasure P (fun i ω => K i ω / n i) l (fun _ => 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => P {ω | ∃ a ≤ n i, ∃ b ≤ n i, |(b : ℝ) - a| ≤ K i ω ∧
      ε * Real.sqrt (n i) ≤ |∑ k ∈ Finset.range b, X k ω - ∑ k ∈ Finset.range a, X k ω|})
      l (𝓝 0) := by sorry

end ScheduledQueue.Diffusion
