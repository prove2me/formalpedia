-- Prove2me | Theorems.hex_5c.hex_9e.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_4
-- name    : GPhNGIDiffusion.OccupationCLT.eq_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:41.44763+00:00
-- url     : https://prove2.me/theorems/5c9e561d-3a4c-5bf1-b1aa-303a40a9c006
-- title:
--   (3.4) — $\nabla g_\varepsilon(x)=-R+\dot\rho_\varepsilon(e'x)(R-\alpha I)pe'$ and $0\le\dot\rho_\varepsilon\le1$
-- statement:
--   Fix $\varepsilon\in(0,1)$ and let $\rho_\varepsilon:\mathbb R\to\mathbb R$ be the mollifier of $y\mapsto y^+$ from p. 13:
--   $$
--   \rho_\varepsilon(y)=\begin{cases}0,& y<-\varepsilon,\\ y,& y>\varepsilon,\\ \dfrac{3\varepsilon}{16}-\dfrac{y^4}{16\varepsilon^3}+\dfrac{3y^2}{8\varepsilon}+\dfrac y2,& |y|\le\varepsilon.\end{cases}
--   $$
--   Let $g_\varepsilon(x)=-\beta p-Rx+\rho_\varepsilon(e'x)(R-\alpha I)p$ be the mollified drift (3.3) on $\mathbb R^d$. Then:
--
--   1. $\rho_\varepsilon$ is differentiable at every point, and its derivative satisfies $0\le\dot\rho_\varepsilon(y)\le1$ for all $y$; in particular $\|\dot\rho_\varepsilon\|_\infty\le1$.
--   2. $\dot\rho_\varepsilon(y)=0$ for $y<-\varepsilon$ and $\dot\rho_\varepsilon(y)=1$ for $y>\varepsilon$.
--   3. $g_\varepsilon$ is (Fréchet) differentiable at every $x\in\mathbb R^d$, with
--   $$
--   \nabla g_\varepsilon(x)=-R+\dot\rho_\varepsilon(e'x)\,(R-\alpha I)p\,e' .
--   $$
--
--   This is display (3.4) of the paper together with the bound $\|\dot\rho_\varepsilon\|_\infty\le 1$ stated just before it. Items 1–2 give the pointwise limit $\dot\rho_\varepsilon(y)\to\mathbf 1_{\{y>0\}}$ for $y\ne0$, which is what makes $\nabla g_\varepsilon\to\nabla\tilde g$ off the hyperplane $e'x=0$; item 3 is the input for the operator-norm bound (3.8) and for the Jacobian flows of the mollified diffusion.
--
--   **Formalization Note** $\dot\rho_\varepsilon$ is Lean's `deriv (rho ε)`; item 1 asserts that it is a genuine derivative (`HasDerivAt`), so it is not the junk value $0$. The matrix $(R-\alpha I)pe'$ is `M.Q`, acting on $\mathbb R^d$ through `mat`.
-- source:
--   Jin, Pang, Xu, Xu, An Approximation to the Invariant Measure of the Limiting Diffusion of G/Ph/n+GI Queues in the Halfin-Whitt Regime and Related Asymptotics, arXiv:2209.07361v1, p. 13, display (3.4) and the line before it (||rho_eps'||_inf <= 1).

import Mathlib
import Definitions.hex_71.hex_b3.Def_GPhNGIDiffusion_OccupationCLT_Mollified
open Filter Topology

namespace GPhNGIDiffusion.OccupationCLT

/-- (3.4), p. 13, and `‖ρ̇_ε‖_∞ ≤ 1`. For `ε ∈ (0, 1)` the mollifier `ρ_ε` is differentiable with
`0 ≤ ρ̇_ε ≤ 1`, `ρ̇_ε = 0` on `(−∞, −ε)` and `ρ̇_ε = 1` on `(ε, ∞)`; and the mollified drift is
differentiable with `∇g_ε(x) = −R + ρ̇_ε(e′x)(R − αI)pe′`. -/
theorem eq_3_4 {d : ℕ} (M : Model d) (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ y : ℝ, HasDerivAt (rho ε) (deriv (rho ε) y) y) ∧
    (∀ y : ℝ, 0 ≤ deriv (rho ε) y ∧ deriv (rho ε) y ≤ 1) ∧
    (∀ y : ℝ, y < -ε → deriv (rho ε) y = 0) ∧
    (∀ y : ℝ, ε < y → deriv (rho ε) y = 1) ∧
    ∀ x : E d, HasFDerivAt (M.gEps ε) (-mat M.R + deriv (rho ε) (eDot x) • mat M.Q) x := by sorry

end GPhNGIDiffusion.OccupationCLT
