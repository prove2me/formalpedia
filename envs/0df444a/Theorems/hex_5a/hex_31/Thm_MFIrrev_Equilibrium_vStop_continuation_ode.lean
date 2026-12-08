-- Prove2me | Theorems.hex_5a.hex_31.Thm_MFIrrev_Equilibrium_vStop_continuation_ode
-- name    : MFIrrev.Equilibrium.vStop_continuation_ode
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:20.986485+00:00
-- url     : https://prove2.me/theorems/5a311686-137c-50ab-a268-ab4ac5a15199
-- title:
--   The stopping value solves the ODE of (4.17) in the continuation region
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j,\varphi_j,\zeta_j>0$, $p_j\in(0,1)$, $\alpha\in(0,1)$, $\varphi_j>\rho+\delta$ and Assumption 2.1, $\rho>2\max\{\sigma_1^2,\sigma_2^2\}$. For capacities $Q_j>0$ write $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$, and let $v$ be the value function (4.13) of the optimal stopping problem,
--
--   $$v(x,i)=\inf_{\tau}\bar E_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big],$$
--
--   with $\bar X$ the process (4.14). Let $a=(a_1,a_2)$ with $a_j\ge0$ describe the continuation regions, in the sense that for every $y>0$
--
--   $$v(y,j)<\kappa\iff y>a_j .$$
--
--   Then, for each regime $j$:
--
--   1. $v(\cdot,j)$ is twice continuously differentiable on the continuation region $(a_j,\infty)$;
--   2. $v$ satisfies the equation of the continuation region in (4.17): for every $y>a_j$,
--
--   $$(\bar{\mathcal L}-(\rho+\delta))v(y,j)+\eta_j-2cy=0,$$
--
--   where $\bar{\mathcal L}$ is the generator (4.15), $\bar{\mathcal L}u(y,j)=\tfrac12\sigma_j^2y^2u''(y,j)-(\delta-\sigma_j^2)yu'(y,j)+\sum_kP_{jk}u(y,k)$, and $P=\begin{pmatrix}-p_1&p_1\\p_2&-p_2\end{pmatrix}$ is the generator matrix (2.1).
--
--   These are the continuation-region parts of Proposition 4.2(ii): $v(\cdot,i)\in C^2(\mathcal C_i)$ and the second line of (4.17). They come from the strong Markov property of $(\bar X,\varepsilon)$, through which $v$ solves a Dirichlet problem for the generator in the continuation region.
--
--   **Formalization Note** The continuation region is encoded by the hypothesis `hreg` (the corrected orientation $\mathcal C_j=\{y>a_j\}$, as in the platform statement of Proposition 4.2), and the generator is the platform definition `genLbar`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2(ii) and the second line of (4.17), pp. 15–16; proof in Appendix A, p. 27 (via Ferrari–Rodosthenous 2020, Proposition 4.1 and Theorem 4.3)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_continuation_ode (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
    (∀ j, ContDiffOn ℝ 2 (fun y => vStop m P S Q y j) (Ioi (a j))) ∧
    (∀ j, ∀ y : ℝ, a j < y →
      genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
        + eta m Q j - 2 * m.c * y = 0) := by sorry
end MFIrrev.Equilibrium
