-- Prove2me | Theorems.hex_a0.hex_72.Thm_GPhNGIDiffusion_OccupationCLT_flow_derivative
-- name    : GPhNGIDiffusion.OccupationCLT.flow_derivative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:43:31.200792+00:00
-- url     : https://prove2.me/theorems/a072d740-b62c-57ed-8f37-5cf7951f5c94
-- title:
--   Jacobi flow of the limiting diffusion: $\nabla_u X^x_t = J^x_t u$, $|\nabla_u X^x_t|\le e^{C_{\rm op}t}|u|$
-- statement:
--   Let $X^x$ be the solution flow of the limiting diffusion (1.1),
--
--   $$
--   X^x_t = x+\int_0^t g(X^x_s)\,ds+\sigma B_t,\qquad g(x)=-\beta p-Rx+(R-\alpha I)p\,(e'x)^+ ,
--   $$
--
--   and let $\nabla\widetilde g(x)=-R+1_{\{e'x>0\}}(R-\alpha I)pe'$ (p. 14). Fix $x,u\in\mathbb R^d$. Then almost surely there is a continuous solution $\xi=\nabla_uX^x$ of the linearized (Jacobi) equation
--
--   $$
--   \xi_t \;=\; u+\int_0^t \nabla\widetilde g(X^x_s)\,\xi_s\,ds,\qquad t\ge0,
--   $$
--
--   that is, $\xi_t=J^x_t u$, such that for every $t\ge0$ the map $\delta\mapsto X^{x+\delta u}_t$ is differentiable at $\delta=0$ with
--
--   $$
--   \lim_{\delta\to0}\frac{X^{x+\delta u}_t-X^x_t}{\delta}=\xi_t ,\qquad |\xi_t|\le e^{C_{\rm op}t}\,|u|,
--   $$
--
--   where $C_{\rm op}=\|R\|_{\rm op}+\|(R-\alpha I)pe'\|_{\rm op}$.
--
--   This is the Jacobi flow of Section 3.2.1 for the non-mollified diffusion: the identity (3.6) $\nabla_uX_t=J_tu$ and the bound (3.7) $|\nabla_uX^x_t|\le e^{C_{\rm op}t}|u|$. The drift $g$ is not differentiable on the hyperplane $\{e'x=0\}$, but almost surely the path spends Lebesgue-null time there, so the flow is still differentiable in the initial condition, with the derivative driven by $\nabla\widetilde g$. This is the pathwise input for the Bismut-type gradient formula.
--
--   **Formalization Note** `M.gradTilde` is $\nabla\widetilde g$ and `M.Cop` is $C_{\rm op}$. The almost-sure set does not depend on $t$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Section 3.2.1 'Moment estimates and Jacobi flows', p. 14: definition of the Jacobi flow, eq. (3.6) (hJaF1), definition of nabla g-tilde and J^x_{s,t}, and the bound |nabla_u X_t^x| <= e^{C_op t}|u| after eq. (3.7) (e:JJe).

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Definitions.hex_bc.hex_73.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem flow_derivative {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x u : E d) :
    ∀ᵐ ω ∂P, ∃ ξ : ℝ≥0 → E d, Continuous ξ ∧
      (∀ t : ℝ≥0, ξ t = u + ∫ s in (0 : ℝ)..(t : ℝ), M.gradTilde (X x s.toNNReal ω) (ξ s.toNNReal)) ∧
      ∀ t : ℝ≥0, HasDerivAt (fun δ : ℝ => X (x + δ • u) t ω) (ξ t) 0 ∧
        ‖ξ t‖ ≤ ‖u‖ * Real.exp (M.Cop * t) := by sorry

end GPhNGIDiffusion.OccupationCLT
