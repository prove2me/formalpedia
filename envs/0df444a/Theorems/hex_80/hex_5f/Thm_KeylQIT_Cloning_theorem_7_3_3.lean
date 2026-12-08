-- Prove2me | Theorems.hex_80.hex_5f.Thm_KeylQIT_Cloning_theorem_7_3_3
-- name    : KeylQIT.Cloning.theorem_7_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:31.672997+00:00
-- url     : https://prove2.me/theorems/805f7fbc-b2c1-5004-95dc-eaac18623204
-- title:
--   Theorem 7.3.3: $\lim_{N}\lim_{M}F_{R,1}(N,M)=1$ (7.77) and $\lim F_{R,\rm all}(N,M)=\Phi(\mu)$ as $N\to\infty$, $M/N\to\mu$ (7.78)
-- statement:
--   Let $\mathcal H=\mathbb C^2$ and $0<\vartheta\le1$, with $F_{R,1}(N,M)$, $F_{R,\rm all}(N,M)$ the optimal purification fidelities (7.10) (suprema over all channels). Then
--   1. for every $N$, $F_{R,1}(N,M)$ has a limit $L(N)$ as $M\to\infty$, and $L(N)\to1$ as $N\to\infty$: $\lim_{N\to\infty}\lim_{M\to\infty}F_{R,1}(N,M)=1$ (7.77);
--   2. for every $\mu\ge0$ and all sequences $N_k\to\infty$, $M_k$ with $M_k/N_k\to\mu$, $F_{R,\rm all}(N_k,M_k)\to\Phi(\mu)$, where $\Phi(\mu)=\frac{2\vartheta^2}{2\vartheta^2+\mu(1-\vartheta)}$ if $\mu\le\vartheta$ and $\Phi(\mu)=\frac{2\vartheta^2}{\mu(1+\vartheta)}$ if $\mu\ge\vartheta$ (7.78).
--
--   The (7.78) clause overlaps the Open platform goal `KWPurify.Rate.eq_10` (stated there for $0<\vartheta<1$, $\mu>0$); it is stated here so that the item covers the whole theorem.
--
--   Differences from the source:
--   - generalization: $\vartheta=\tanh\beta\in(0,1)$ → $0<\vartheta\le1$; reason: adds the noiseless case $\vartheta=1$ (optimal cloning), which the text on p. 108 says the results contain (\"we only have to set $\vartheta=1$\"); for $\vartheta<1$ it is the book's statement
--   - reading: $\lim_{N\to\infty}\lim_{M\to\infty}F_{R,1}(N,M)=1$ → there is $L$ with $F_{R,1}(N,M)\to L(N)$ as $M\to\infty$ for every $N$ and $L(N)\to1$; reason: the iterated limit asserts that the inner limits exist
--   - reading: $\lim_{N\to\infty,\,M/N\to\mu}F_{R,\rm all}(N,M)$ → the limit along every sequence $(N_k,M_k)$ with $N_k\to\infty$ and $M_k/N_k\to\mu$, for every rate $\mu\ge0$; reason: the joint limit in the book, read in its strongest form; the rate $\mu=M/N$ ranges over $[0,\infty)$
--   - reading: (7.5) $\inf_{j=1,\dots,N}$ → $j$ ranges over the $M$ output sites; reason: $\sigma^{(j)}\in\mathcal B(\mathcal H^{\otimes M})$ (7.1) is defined for $j\le M$
--   - reading: (7.10) $\inf_T$ → the supremum over channels; reason: the text calls it \"the maximal value\" and says \"the supremum is taken over all channels\"
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 7.3.3, p. 108

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic

open MixedCloning.Optimal Filter Topology

namespace KeylQIT.Cloning

/-- Keyl, arXiv:quant-ph/0202122v1, Theorem 7.3.3, p. 108. Qubits (`H = ℂ²`) and noise parameter
`0 < ϑ ≤ 1`.
* (7.77): for every `N` the optimal one-particle purification fidelity `F_{R,1}(N, M)` (7.10)
  converges as `M → ∞`, and these limits converge to `1` as `N → ∞`:
  `lim_{N→∞} lim_{M→∞} F_{R,1}(N, M) = 1`.
* (7.78): for every rate `μ ≥ 0` and all sequences `N_k → ∞`, `M_k` with `M_k / N_k → μ`, the optimal
  all-particle purification fidelity `F_{R,all}(N_k, M_k)` converges to
  `Φ(μ) = 2ϑ²/(2ϑ² + μ(1 − ϑ))` if `μ ≤ ϑ` and `Φ(μ) = 2ϑ²/(μ(1 + ϑ))` if `μ ≥ ϑ`. -/
theorem theorem_7_3_3 (ϑ : ℝ) (h0 : 0 < ϑ) (h1 : ϑ ≤ 1) :
    (∃ L : ℕ → ℝ, (∀ N : ℕ, Tendsto (fun M : ℕ => optimalFR1 2 N M ϑ) atTop (𝓝 (L N))) ∧
      Tendsto L atTop (𝓝 1)) ∧
    ∀ (μ : ℝ), 0 ≤ μ → ∀ (N M : ℕ → ℕ),
      Tendsto (fun k => (N k : ℝ)) atTop atTop →
      Tendsto (fun k => (M k : ℝ) / (N k : ℝ)) atTop (𝓝 μ) →
      Tendsto (fun k => optimalFRAll 2 (N k) (M k) ϑ) atTop
        (𝓝 (if μ ≤ ϑ then 2 * ϑ ^ 2 / (2 * ϑ ^ 2 + μ * (1 - ϑ))
          else 2 * ϑ ^ 2 / (μ * (1 + ϑ)))) := by sorry

end KeylQIT.Cloning
