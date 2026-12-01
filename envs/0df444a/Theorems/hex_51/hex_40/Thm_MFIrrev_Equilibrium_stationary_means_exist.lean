-- Prove2me | Theorems.hex_51.hex_40.Thm_MFIrrev_Equilibrium_stationary_means_exist
-- name    : MFIrrev.Equilibrium.stationary_means_exist
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:24:37.066853+00:00
-- url     : https://prove2.me/theorems/5140a740-cd05-53eb-a565-05355cab71f7
-- title:
--   Stationary regime-wise means of the barrier-controlled capacity exist and depend continuously on the barriers
-- statement:
--   Assume the standing assumptions ($\delta>0$, $\sigma_j>0$, $0<p_j<1$), Assumption 2.1 ($\rho,c,\kappa,\zeta_j>0$, $0<\alpha<1$, $\varphi_j>\rho+\delta$, $2\max_j\sigma_j^2<\rho$), $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$, and that the characteristic function $\bar\phi$ of (4.29) has no root in $[-1,0)$. Fix an initial capacity $x>0$ and an initial regime $i$.
--
--   For barriers $a=(a_1,a_2)\in(0,\infty)^2$ let $X^{a}$ be the capacity controlled by the barrier (reflection) control (4.11) at $a$, started at $(x,i)$. Then there is a map $M:(0,\infty)^2\to\mathbb R^2$ such that
--
--   1. $M$ is continuous on $(0,\infty)^2$;
--   2. for every $a\in(0,\infty)^2$ the pair $(X^a_t,\varepsilon_t)$ has a limit law $p^a_\infty$ (convergence of $\mathbb E_{(x,i)}[f(X^a_t,\varepsilon_t)]$ for all bounded continuous $f$), the regime-wise first moments are finite, and
--
--   $$\int_{\mathbb R} y\,p^a_\infty(dy,j)=M_j(a),\qquad j=1,2.$$
--
--   This collects the existence of the stationary distribution (Proposition 4.6), the finiteness and explicit form of its regime-wise means (Corollary 4.7), and the continuity of the means in the barriers (Step 2 of the proof of Theorem 4.1). With the proved monotonicity and positivity of $M$ it yields the map $a\mapsto M(a)$ that drives the fixed-point argument for the equilibrium aggregate.
--
--   **Formalization Note** The statement is required for all $a\in(0,\infty)^2$; the source writes out the case $a_1<a_2$ only.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.6 (p. 22), Corollary 4.7 (p. 22) and proof of Theorem 4.1, Existence, Step 2 (p. 23): continuity of the stationary means in the barriers

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem stationary_means_exist (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Mf : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContinuousOn Mf {a | ∀ j, 0 < a j} ∧
      ∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
          Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
          ∫ z, (if z.2 = j then z.1 else 0) ∂μ = Mf a j := by sorry
end MFIrrev.Equilibrium
