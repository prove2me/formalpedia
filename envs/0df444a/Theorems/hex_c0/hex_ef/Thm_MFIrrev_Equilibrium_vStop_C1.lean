-- Prove2me | Theorems.hex_c0.hex_ef.Thm_MFIrrev_Equilibrium_vStop_C1
-- name    : MFIrrev.Equilibrium.vStop_C1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:23.610456+00:00
-- url     : https://prove2.me/theorems/c0efb2dd-1b3f-53d6-b753-0d904a69ac76
-- title:
--   The stopping value $v(\cdot,j)$ is $C^1$ on $(0,\infty)$
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, fix $Q\in(0,\infty)^2$ and let $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$ be the value function of the optimal stopping problem (4.13), with $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ the process (4.14) started at $x$.
--
--   Then for each regime $j$, $v(\cdot,j)\in C^1((0,\infty))$ (smooth fit).
--
--   This is the first regularity statement of Proposition 4.2-(ii), obtained in the paper by adapting Proposition 4.1 and Theorem 4.3 of Ferrari and Rodosthenous (2020).
--
--   **Formalization Note** `vStop m P S Q x j` is $v(x,j)$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2-(ii) (p. 16) and its proof in Appendix A (p. 28), via Ferrari–Rodosthenous (2020), Prop. 4.1 and Thm. 4.3

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_C1 (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∀ j, ContDiffOn ℝ 1 (fun y => vStop m P S Q y j) (Ioi 0) := by sorry
end MFIrrev.Equilibrium
