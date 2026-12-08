-- Prove2me | Theorems.hex_c9.hex_8e.Thm_MFIrrev_Equilibrium_hitTime_value
-- name    : MFIrrev.Equilibrium.hitTime_value
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T18:37:47.785419+00:00
-- url     : https://prove2.me/theorems/c98e5972-e371-5384-92a5-0d168a28d8e7
-- title:
--   The hitting time $\tau^\star$ attains the stopping value $v(x,i)$
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, fix $Q\in(0,\infty)^2$ and let $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$ be the value function of the optimal stopping problem (4.13), with $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ the process (4.14) started at $x$.
--
--   Let $a_1,a_2\ge0$ be thresholds of $v$ (for $y>0$, $v(y,j)<\kappa$ iff $y>a_j$). Then for every $x>0$ and initial regime $i$, the hitting time
--   $$\tau^\star=\inf\{t\ge0:\bar X_t\le a_{\varepsilon_t}\}$$
--   is optimal: the expected payoff of (4.13) at $\tau^\star$ equals $v(x,i)$,
--   $$\bar{\mathbb E}_{(x,i)}\Big[\int_0^{\tau^\star} e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau^\star}\Big]=v(x,i).$$
--
--   This is the optimality half of Proposition 4.2-(iii), which the paper derives from the continuity of $v$ by standard optimal stopping theory (Peskir and Shiryaev, 2006). The measurability half (that $\tau^\star$ is a stopping time) is a separate statement.
--
--   **Formalization Note** `vStop m P S Q x j` is $v(x,j)$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2-(iii) (p. 16) and its proof in Appendix A (p. 28)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem hitTime_value (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
    ∀ x : ℝ, 0 < x → ∀ i : Fin 2,
      ∫ ω, stopPayoff m S Q x (hitTime m S a x) ω ∂(Pcond P S i) = vStop m P S Q x i := by sorry
end MFIrrev.Equilibrium
