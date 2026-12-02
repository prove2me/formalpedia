-- Prove2me | Theorems.hex_c5.hex_1d.Thm_MFIrrev_Equilibrium_vStop_lt_kappa
-- name    : MFIrrev.Equilibrium.vStop_lt_kappa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:11.862173+00:00
-- url     : https://prove2.me/theorems/c51df2b4-139f-5af7-b106-769bf90ee3f6
-- title:
--   Immediate stopping is not optimal where $\eta_j-2cx-(\rho+\delta)\kappa<0$
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, fix $Q\in(0,\infty)^2$ and let $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$ be the value function of the optimal stopping problem (4.13), with $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ the process (4.14) started at $x$.
--
--   If $x>0$ satisfies
--   $$\eta_j-2cx-(\rho+\delta)\kappa<0,$$
--   then $v(x,j)<\kappa$, i.e. $(x,j)$ belongs to the continuation region $\mathcal C$.
--
--   This is the inclusion $\{(x,i):\eta_i-2cx-(\rho+\delta)\kappa<0\}\subset\mathcal C$ used in the proof of Proposition 4.2-(i); it follows from the integration-by-parts representation $v(x,i)=\kappa+\inf_\tau\bar{\mathbb E}_{(x,i)}\big[\int_0^\tau e^{-(\rho+\delta)s}(\eta_{\varepsilon_s}-2c\bar X_s-(\rho+\delta)\kappa)ds\big]$.
--
--   **Formalization Note** `vStop m P S Q x j` is $v(x,j)$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.2 (p. 28), the inclusion {η_i − 2cx − (ρ+δ)κ < 0} ⊂ 𝒞 and the integration-by-parts formula for v^Q

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_lt_kappa (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ∀ y : ℝ, 0 < y → eta m Q j - 2 * m.c * y - (m.ρ + m.δ) * m.κ < 0 →
      vStop m P S Q y j < m.κ := by sorry
end MFIrrev.Equilibrium
