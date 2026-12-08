-- Prove2me | Theorems.hex_68.hex_d4.Thm_BOLDSelect_Balance_envelope_hasFDerivAt
-- name    : BOLDSelect.Balance.envelope_hasFDerivAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:17:38.039039+00:00
-- url     : https://prove2.me/theorems/68d467a5-18d3-509a-9946-4ba00bc2a040
-- title:
--   Envelope theorem: $\partial_a\Gamma=f(u^*)$, $\partial_b\Gamma=g(u^*)$ for $\Gamma(a,b)=\inf_u af(u)+bg(u)$
-- statement:
--   **Envelope theorem for the pairwise rate (4): the partial derivatives of $\Gamma_x$ are the individual rate functions.**
--
--   Let $f,g:\mathbb R\to\mathbb R$, and let $\Gamma:\mathbb R^2\to\mathbb R$ be a lower envelope of the linear family $(a,b)\mapsto af(u)+bg(u)$, $u\in\mathbb R$. Precisely, near a point $z_0=(a_0,b_0)$ assume:
--
--   1. $\Gamma(a,b)\le af(u)+bg(u)$ for every $u$ (and at $z_0$ itself);
--   2. the infimum is attained at a selected minimizer $U(a,b)$: $\Gamma(a,b)=af(U(a,b))+bg(U(a,b))$;
--   3. $f(U(a,b))\to f(U(z_0))$ and $g(U(a,b))\to g(U(z_0))$ as $(a,b)\to z_0$.
--
--   Then $\Gamma$ is differentiable at $z_0$ and
--   $$\frac{\partial\Gamma}{\partial a}(z_0)=f\big(U(z_0)\big),\qquad\frac{\partial\Gamma}{\partial b}(z_0)=g\big(U(z_0)\big).$$
--
--   Apply this to the pairwise rate (4),
--   $$\Gamma_x(\alpha_{x^*},\alpha_x)=\inf_u\ \alpha_{x^*}I_{x^*}(u;\mu_{x^*})+\alpha_xI_x(u;\mu_x),$$
--   whose infimum is attained at the unique $u_{x^*,x}(\alpha_{x^*},\alpha_x)$ solving (9). The theorem gives
--   $$\partial_{\alpha_{x^*}}\Gamma_x=I_{x^*}(u_{x^*,x};\mu_{x^*}),\qquad\partial_{\alpha_x}\Gamma_x=I_x(u_{x^*,x};\mu_x).$$
--   This is the computation behind the paper's remark on p. 3370 that "after some algebra" the KKT conditions of (2) become (5)–(6). With these partial derivatives, `optimal_total_balance_of_hasFDerivAt` turns optimality into the total balance condition (5), $\sum_{x\ne x^*}I_{x^*}(u_{x^*,x};\mu_{x^*})/I_x(u_{x^*,x};\mu_x)=1$.
--
--   **Formalization Note.** Conditions 1–3 are required eventually in the neighbourhood filter of $z_0$. The derivative is stated as `HasFDerivAt` on $\mathbb R\times\mathbb R$ with derivative $f(U(z_0))\,da+g(U(z_0))\,db$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the partial derivatives of the pairwise rate (4) entering the KKT conditions (5)-(6) of problem (2) ('after some algebra'); Danskin envelope argument

import Mathlib

open Filter Topology Asymptotics

namespace BOLDSelect.Balance

theorem envelope_hasFDerivAt (Γ : ℝ × ℝ → ℝ) (f g : ℝ → ℝ) (U : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ)
    (hle : ∀ᶠ z in 𝓝 z₀, ∀ u, Γ z ≤ z.1 * f u + z.2 * g u)
    (hle₀ : ∀ u, Γ z₀ ≤ z₀.1 * f u + z₀.2 * g u)
    (heq : ∀ᶠ z in 𝓝 z₀, Γ z = z.1 * f (U z) + z.2 * g (U z))
    (heq₀ : Γ z₀ = z₀.1 * f (U z₀) + z₀.2 * g (U z₀))
    (hf : Tendsto (fun z => f (U z)) (𝓝 z₀) (𝓝 (f (U z₀))))
    (hg : Tendsto (fun z => g (U z)) (𝓝 z₀) (𝓝 (g (U z₀)))) :
    HasFDerivAt Γ (f (U z₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      g (U z₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) z₀ := by sorry

end BOLDSelect.Balance
