-- Prove2me | Theorems.hex_c8.hex_32.Thm_MFIrrev_Equilibrium_thresholds_lower_bound
-- name    : MFIrrev.Equilibrium.thresholds_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:08:23.537388+00:00
-- url     : https://prove2.me/theorems/c832879e-8d7f-5bd5-b23a-de02d2d36ffb
-- title:
--   Free boundaries of (4.13) exist and are bounded below uniformly in $Q$
-- statement:
--   Assume the standing assumptions ($\delta>0$, $\sigma_j>0$, $0<p_j<1$), Assumption 2.1 ($\rho,c,\kappa,\zeta_j>0$, $0<\alpha<1$, $\varphi_j>\rho+\delta$, $2\max_j\sigma_j^2<\rho$) and $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$.
--
--   For $Q\in(0,\infty)^2$ let $v^Q(y,j)$ be the value of the optimal stopping problem (4.13). Then there is $\underline a=(\underline a_1,\underline a_2)\in(0,\infty)^2$, not depending on $Q$, such that for every $Q\in(0,\infty)^2$ there are free boundaries $a(Q)=(a_1(Q),a_2(Q))$ with
--
--   $$v^Q(y,j)<\kappa\iff y>a_j(Q)\qquad(y>0,\ j=1,2),\qquad\text{and}\qquad a_j(Q)\ge\underline a_j .$$
--
--   Existence of the boundaries is Proposition 4.2(i); the uniform lower bound is Step 3 of the proof of Theorem 4.1, obtained by comparing $v^Q$ with the value $\underline v$ of the stopping problem in which $\eta^Q_i$ is replaced by its lower bound $\varphi_i$. It is the lower edge of the box on which the fixed-point map $\mathcal R$ is studied.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.2(i) (p. 15) and proof of Theorem 4.1, Existence, Step 3 (pp. 23–24): a_i(Q) ≥ a̲_i > 0

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem thresholds_lower_bound (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ aLow : Fin 2 → ℝ, (∀ j, 0 < aLow j) ∧
      ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → ∃ a : Fin 2 → ℝ, (∀ j, aLow j ≤ a j) ∧
        ∀ j, ∀ y : ℝ, 0 < y → (vStop m P S Q y j < m.κ ↔ a j < y) := by sorry
end MFIrrev.Equilibrium
