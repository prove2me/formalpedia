-- Prove2me | Theorems.hex_64.hex_6b.Thm_GPhNGIDiffusion_OccupationCLT_eq_3_8_3_9
-- name    : GPhNGIDiffusion.OccupationCLT.eq_3_8_3_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:46.762686+00:00
-- url     : https://prove2.me/theorems/646badee-17b2-53ee-ad0d-1e4302b07de5
-- title:
--   (3.8)–(3.9) — $\|\nabla g_\varepsilon\|_{\rm op},\|\nabla\tilde g\|_{\rm op}\le C_{\rm op}$ and $\|J_{s,t}\|_{\rm op}\le e^{C_{\rm op}(t-s)}$
-- statement:
--   Let $C_{\rm op}=\|R\|_{\rm op}+\|(R-\alpha I)pe'\|_{\rm op}$ as in (1.8), let $g_\varepsilon$ be the mollified drift (3.3) ($0<\varepsilon<1$), and let
--   $$
--   \nabla\tilde g(x)=-R+\mathbf 1_{\{e'x>0\}}(R-\alpha I)pe' .
--   $$
--   Then:
--
--   1. (3.8) For every $x\in\mathbb R^d$ and $\varepsilon\in(0,1)$, $\ \|\nabla g_\varepsilon(x)\|_{\rm op}\le C_{\rm op}$ and $\|\nabla\tilde g(x)\|_{\rm op}\le C_{\rm op}$.
--   2. (3.9) Let $Y:[0,\infty)\to\mathbb R^d$ be any path and let $J_{s,t}$, $0\le s\le t$, be a propagator of the linear equation $\partial_tJ_{s,t}=A(t)J_{s,t}$, $J_{s,s}=I$, where $A(t)=\nabla g_\varepsilon(Y_t)$ or $A(t)=\nabla\tilde g(Y_t)$. Then
--   $$
--   \|J_{s,t}\|_{\rm op}\le e^{C_{\rm op}(t-s)},\qquad 0\le s\le t<\infty .
--   $$
--
--   Applied pathwise with $Y=X^{\varepsilon,x}(\omega)$ or $Y=X^x(\omega)$, item 2 is the bound $\|J^{x}_{s,t}\|_{\rm op},\|J^{\varepsilon,x}_{s,t}\|_{\rm op}\le e^{C_{\rm op}(t-s)}$ of (3.9), which gives $|\nabla_uX^x_t|\le e^{C_{\rm op}t}|u|$ and feeds the moment bounds (3.15) on the Bismut weights in Lemma 3.6.
--
--   **Formalization Note** A propagator is formalized by `IsPropagator`: $t\mapsto J_{s,t}$ is continuous on $[s,\infty)$ and $J_{s,t}=I+\int_s^tA(r)J_{s,r}\,dr$ (not the paper's matrix exponential $\exp\int_s^t A$, which does not solve the equation when the matrices do not commute). The bound holds for every path $Y$, with no measurability assumption.
-- source:
--   Jin, Pang, Xu, Xu, An Approximation to the Invariant Measure of the Limiting Diffusion of G/Ph/n+GI Queues in the Halfin-Whitt Regime and Related Asymptotics, arXiv:2209.07361v1, p. 14, displays (3.8) and (3.9).

import Mathlib
import Definitions.hex_bc.hex_73.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- (3.8)–(3.9), p. 14. `‖∇g_ε(x)‖_op ≤ C_op` for `ε ∈ (0, 1)` and `‖∇g̃(x)‖_op ≤ C_op` for all
`x` (3.8); consequently, along any path `Y`, every propagator `J_{s,t}` of `∂ₜJ = ∇g_ε(Y_t)J` or
of `∂ₜJ = ∇g̃(Y_t)J` satisfies `‖J_{s,t}‖_op ≤ e^{C_op(t−s)}` for `0 ≤ s ≤ t` (3.9). -/
theorem eq_3_8_3_9 {d : ℕ} (M : Model d) :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E d, ‖M.gradEps ε x‖ ≤ M.Cop) ∧
    (∀ x : E d, ‖M.gradTilde x‖ ≤ M.Cop) ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ (Y : ℝ≥0 → E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d),
      IsPropagator (fun r => M.gradEps ε (Y r)) J →
      ∀ s t : ℝ≥0, s ≤ t → ‖J s t‖ ≤ Real.exp (M.Cop * ((t : ℝ) - s))) ∧
    (∀ (Y : ℝ≥0 → E d) (J : ℝ≥0 → ℝ≥0 → E d →L[ℝ] E d),
      IsPropagator (fun r => M.gradTilde (Y r)) J →
      ∀ s t : ℝ≥0, s ≤ t → ‖J s t‖ ≤ Real.exp (M.Cop * ((t : ℝ) - s))) := by sorry

end GPhNGIDiffusion.OccupationCLT
