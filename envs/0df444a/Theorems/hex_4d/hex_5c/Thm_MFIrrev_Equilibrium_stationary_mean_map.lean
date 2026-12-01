-- Prove2me | Theorems.hex_4d.hex_5c.Thm_MFIrrev_Equilibrium_stationary_mean_map
-- name    : MFIrrev.Equilibrium.stationary_mean_map
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:08:23.976709+00:00
-- url     : https://prove2.me/theorems/4d5c2ec7-f0a7-58ce-bbae-00c37e28078a
-- title:
--   Stationary regime-wise means of the reflected capacity: existence, continuity, monotonicity
-- statement:
--   Assume the standing assumptions ($\delta>0$, $\sigma_j>0$, $0<p_j<1$), Assumption 2.1 ($\rho,c,\kappa,\zeta_j>0$, $0<\alpha<1$, $\varphi_j>\rho+\delta$, $2\max_j\sigma_j^2<\rho$) and $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$. Assume moreover that $\bar\phi$ of (4.29) has no root in $[-1,0)$ (so that $1+\theta_2<0$), and fix an initial state $(x,i)$ with $x>0$.
--
--   Then there is a map $a\mapsto M(a)=(M_1(a),M_2(a))$ on barrier pairs $a\in(0,\infty)^2$ such that
--
--   1. for every $a\in(0,\infty)^2$, the process $(X^{I^\star(a)}_t,\varepsilon_t)$ controlled by the barrier control (4.11) at $a$ has a stationary distribution $p^a_\infty$ (limit law under $\mathbb P_{(x,i)}$) with finite regime-wise first moments
--   $$M_j(a)=\int_0^\infty x\,p^a_\infty(dx,j),\qquad j=1,2;$$
--   2. $M$ is continuous on $(0,\infty)^2$;
--   3. $M$ is nondecreasing: $a\le a'$ componentwise implies $M_j(a)\le M_j(a')$;
--   4. $M_j(a)>0$.
--
--   Item 1 is Proposition 4.6 with Corollary 4.7 (stated in the source for $a_1<a_2$; the case $a_1>a_2$ is the same after relabelling the regimes, and $a_1=a_2$ is the degenerate case), item 2 is Step 2 of the proof of Theorem 4.1, and item 3 is the comparison argument of Step 3 (larger reflection barriers give a larger reflected capacity).
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Proposition 4.6 and Corollary 4.7 (pp. 22–23), proof of Theorem 4.1, Existence, Steps 2–3 (pp. 23–24)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem stationary_mean_map (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Mf : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContinuousOn Mf {a | ∀ j, 0 < a j} ∧
      (∀ a a' : Fin 2 → ℝ, (∀ j, 0 < a j) → (∀ j, a j ≤ a' j) → ∀ j, Mf a j ≤ Mf a' j) ∧
      (∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) → ∀ j, 0 < Mf a j) ∧
      ∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
          Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
          ∫ z, (if z.2 = j then z.1 else 0) ∂μ = Mf a j := by sorry
end MFIrrev.Equilibrium
