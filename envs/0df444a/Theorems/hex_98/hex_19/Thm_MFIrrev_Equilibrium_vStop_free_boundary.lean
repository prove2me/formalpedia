-- Prove2me | Theorems.hex_98.hex_19.Thm_MFIrrev_Equilibrium_vStop_free_boundary
-- name    : MFIrrev.Equilibrium.vStop_free_boundary
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:12.178016+00:00
-- url     : https://prove2.me/theorems/981997ad-2eda-5fad-9b75-a8cdb4ab1dc8
-- title:
--   Free-boundary problem (4.17) for the stopping value, given its thresholds
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, fix $Q\in(0,\infty)^2$ and let $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$ be the value function of the optimal stopping problem (4.13), with $\eta_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ the process (4.14) started at $x$.
--
--   Let $a_1,a_2\ge0$ be thresholds of $v$, i.e. for $y>0$, $v(y,j)<\kappa$ if and only if $y>a_j$. Then for each $j$:
--
--   1. $v(\cdot,j)\in C^2((a_j,\infty))$;
--   2. $v''(\cdot,j)$ is bounded on every compact $K\subset(0,\infty)$ away from $y=a_j$;
--   3. $\big(\bar{\mathcal L}-(\rho+\delta)\big)v(y,j)+\eta_j-2cy\ge0$ for $0<y<a_j$;
--   4. $\big(\bar{\mathcal L}-(\rho+\delta)\big)v(y,j)+\eta_j-2cy=0$ for $y>a_j$,
--
--   where $\bar{\mathcal L}u(y,j)=\tfrac12\sigma_j^2y^2u''(y,j)-(\delta-\sigma_j^2)yu'(y,j)+\sum_kP_{jk}u(y,k)$ is the generator (4.15).
--
--   These are the second-order regularity statements of Proposition 4.2-(ii) and the differential lines of (4.17); the paper obtains them from the strong Markov property, following Ferrari and Rodosthenous (2020).
--
--   **Formalization Note** `vStop m P S Q x j` is $v(x,j)$; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2-(ii) and (4.17) (p. 16); proof in Appendix A (p. 28), via Ferrari–Rodosthenous (2020), Prop. 4.1 and Thm. 4.3

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_free_boundary (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 ≤ a j)
    (hreg : ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y)) :
      (∀ j, ContDiffOn ℝ 2 (fun y => vStop m P S Q y j) (Ioi (a j))) ∧
      (∀ j, ∀ K : Set ℝ, IsCompact K → K ⊆ Ioi 0 → ∃ C : ℝ, ∀ y ∈ K, y ≠ a j →
        |deriv (deriv fun z => vStop m P S Q z j) y| ≤ C) ∧
      (∀ j, ∀ y : ℝ, 0 < y → y < a j →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y ≥ 0) ∧
      (∀ j, ∀ y : ℝ, a j < y →
        genLbar m (fun z k => vStop m P S Q z k) y j - (m.ρ + m.δ) * vStop m P S Q y j
          + eta m Q j - 2 * m.c * y = 0) := by sorry
end MFIrrev.Equilibrium
