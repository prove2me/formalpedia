-- Prove2me | Theorems.hex_a1.hex_d7.Thm_MFIrrev_Equilibrium_vStop_le_kappa
-- name    : MFIrrev.Equilibrium.vStop_le_kappa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:11.50222+00:00
-- url     : https://prove2.me/theorems/a1d7a9e6-f54d-50f7-bf04-55bba29f1918
-- title:
--   The stopping value is at most $\kappa$
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, fix $Q\in(0,\infty)^2$ and let $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$ be the value function of the optimal stopping problem (4.13), with $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ the process (4.14) started at $x$.
--
--   Then $v(x,j)\le\kappa$ for all $x>0$ and both regimes $j$ (stopping immediately costs $\kappa$).
--
--   Together with the threshold property this gives the obstacle conditions $\kappa-v=0$ on the stopping region and $\kappa-v\ge0$ on the continuation region in (4.17).
--
--   **Formalization Note** `vStop m P S Q x j` is $v(x,j)$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, (4.13) with τ = 0; Proposition 4.2-(ii), obstacle lines of (4.17) (p. 16)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_le_kappa (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ∀ y : ℝ, 0 < y → vStop m P S Q y j ≤ m.κ := by sorry
end MFIrrev.Equilibrium
