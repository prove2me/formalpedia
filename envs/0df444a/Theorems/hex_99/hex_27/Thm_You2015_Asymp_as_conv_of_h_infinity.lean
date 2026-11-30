-- Prove2me | Theorems.hex_99.hex_27.Thm_You2015_Asymp_as_conv_of_h_infinity
-- name    : You2015.Asymp.as_conv_of_h_infinity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:21:08.333855+00:00
-- url     : https://prove2.me/theorems/99279ae8-642d-58cd-9632-a8b25d0e5c3f
-- title:
--   $H_\infty$-stability implies almost sure asymptotic stability (core of Theorem 3.4)
-- statement:
--   This is the probabilistic core of Theorem 3.4 of You, Liu, Lu, Mao and Qiu (2015): for the controlled hybrid system (2.1) with discrete-time feedback, $H_\infty$-stability already forces almost sure convergence of every trajectory.
--
--   Let $(\Omega,\mathcal F,\{\mathcal F_t\},\mathbb P)$ carry the stochastic basis of (2.1): a filtration under the usual conditions, an $m$-dimensional $\{\mathcal F_t\}$-Brownian motion $w$ and a right-continuous Markov chain $r$ on $S=\{1,\dots,N\}$. Let $f,u,g$ satisfy Assumption 2.1 (local Lipschitz continuity of $f,g$ and the linear growth bounds $|f(x,i,t)|\le K_1|x|$, $|g(x,i,t)|\le K_2|x|$) and Assumption 2.2 ($|u(x,i,t)-u(y,i,t)|\le K_3|x-y|$, $u(0,i,t)=0$), and let the observation interval satisfy $0<\tau\le \frac{1}{4K_3}$. Let $x$ be a solution of
--
--   $$dx(t)=\big(f(x(t),r(t),t)+u(x(\delta_t),r(t),t)\big)dt+g(x(t),r(t),t)\,dw(t),\qquad x(0)=x_0,$$
--
--   where $\delta_t=[t/\tau]\tau$. If the solution is $H_\infty$-stable,
--
--   $$\int_0^\infty \mathbb E|x(s)|^2\,ds<\infty,$$
--
--   then
--
--   $$\lim_{t\to\infty}x(t)=0\quad\text{almost surely.}$$
--
--   Together with Theorem 3.2 ($H_\infty$-stability under Assumption 3.1 and condition (3.5)) this gives Theorem 3.4. The statement isolates the passage from the integrated second moment to pathwise convergence, which uses only the linear growth of the coefficients and the bound $\tau\le 1/(4K_3)$; no Lyapunov function is needed.
--
--   **Formalization Note** The expectation and the time integral are lower Lebesgue integrals in $[0,\infty]$; time integrals are over $[0,\infty)\subset\mathbb R$ evaluated at `s.toNNReal`. The solution notion is the mission's `SolvesSampledHybridSDE`.
-- source:
--   S. You, W. Liu, J. Lu, X. Mao, Q. Qiu, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, SIAM J. Control Optim. 53(2) (2015) 905–925, https://doi.org/10.1137/140985779, Section 3, proof of Theorem 3.4 (steps 1–3, pp. 913–915), which derives a.s. convergence from (3.6)/(3.24); also S. You PhD thesis (Strathclyde 2016), Theorem 4.3.4.

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_de.hex_06.Def_You2015_Asymp_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Asymp

theorem as_conv_of_h_infinity
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x)
    (hinf : ∫⁻ s in Set.Ici (0 : ℝ), ∫⁻ ω, ‖x s.toNNReal ω‖ₑ ^ 2 ∂P < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0) := by sorry

end You2015.Asymp
