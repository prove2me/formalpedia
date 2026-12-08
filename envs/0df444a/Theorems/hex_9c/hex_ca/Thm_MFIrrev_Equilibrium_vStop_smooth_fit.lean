-- Prove2me | Theorems.hex_9c.hex_ca.Thm_MFIrrev_Equilibrium_vStop_smooth_fit
-- name    : MFIrrev.Equilibrium.vStop_smooth_fit
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T18:02:25.402875+00:00
-- url     : https://prove2.me/theorems/9cca985e-8cf0-5774-b63f-5463cdaa9dd4
-- title:
--   Smooth fit of the stopping value at the free boundary
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j,\varphi_j,\zeta_j>0$, $p_j\in(0,1)$, $\alpha\in(0,1)$, $\varphi_j>\rho+\delta$ and Assumption 2.1, $\rho>2\max\{\sigma_1^2,\sigma_2^2\}$. For capacities $Q_j>0$ write $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$, and let $v$ be the value function (4.13) of the optimal stopping problem,
--
--   $$v(x,i)=\inf_{\tau}\bar E_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big],$$
--
--   with $\bar X$ the process (4.14). Let $a=(a_1,a_2)$ with $a_j\ge0$ describe the continuation regions, in the sense that for every $y>0$
--
--   $$v(y,j)<\kappa\iff y>a_j .$$
--
--   Then $v$ satisfies the smooth-fit condition at every positive free boundary: if $a_j>0$, then
--
--   $$\lim_{y\downarrow a_j}v'(y,j)=0 .$$
--
--   Since $v(\cdot,j)\equiv\kappa$ on the stopping region $(0,a_j]$, this says that the derivative of $v(\cdot,j)$ is continuous across the free boundary. Together with the regularity of $v$ in the continuation region it gives $v(\cdot,j)\in C^1(\mathbb R_+)$, the first assertion of Proposition 4.2(ii).
--
--   **Formalization Note** The derivative is Mathlib's `deriv`, and the one-sided limit is taken along the filter `𝓝[>] (a j)`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2(ii) (v(·,i) ∈ C¹(ℝ₊)), p. 16; proof in Appendix A, p. 27 (via Ferrari–Rodosthenous 2020, Proposition 4.1)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_smooth_fit (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
    ∀ j, 0 < a j →
      Tendsto (deriv fun z => vStop m P S Q z j) (𝓝[>] (a j)) (𝓝 0) := by sorry
end MFIrrev.Equilibrium
