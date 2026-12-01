-- Prove2me | Theorems.hex_bd.hex_c7.Thm_MFIrrev_Equilibrium_theorem_4_1_aggregate_unique
-- name    : MFIrrev.Equilibrium.theorem_4_1_aggregate_unique
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T04:57:26.699916+00:00
-- url     : https://prove2.me/theorems/bdc7e12d-4362-527b-8317-d2ee26a1b426
-- title:
--   Theorem 4.1, uniqueness part — two stationary MFEs have the same aggregate production $Q$
-- statement:
--   Assume the standing conditions of §2 ($\delta,\sigma_i,\rho,c,\kappa,\varphi_i,\zeta_i>0$, $p_i\in(0,1)$, $0<\alpha<1$, $\min_i\varphi_i>\rho+\delta$), Assumption 2.1 ($\rho>2\max\{\sigma_1^2,\sigma_2^2\}$), the root condition $1+\theta_2<0$ (stated as: $\bar\phi$ has no root in $[-1,0)$) and the pinned condition $(\rho+\delta)\kappa<\varphi_j$ for $j=1,2$. Fix an initial state $(x,i)$ with $x>0$.
--
--   If $(I,Q)$ and $(I',Q')$ are both stationary mean-field equilibria for the data $(x,i)$ in the sense of Definition 2.2, then
--   $$Q=Q'.$$
--
--   This is the uniqueness half of Theorem 4.1: the fixed-point problem (4.37) has at most one solution, so the equilibrium aggregate production is unique.
--
--   **Formalization Note.** Regimes are `Fin 2` (index `0` is regime 1); `IsMFE` is Definition 2.2 of the model definition (optimality against every admissible control and the limit law of the actually controlled process).
-- source:
--   Aïd, Basei & Ferrari, A Stationary Mean-Field Equilibrium Model of Irreversible Investment in a Two-Regime Economy, arXiv:2305.00541v1, p. 23, Theorem 4.1 ("There exists a unique solution $Q^\star$ to system (4.37)"), proof "2. Uniqueness", pp. 24–25

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium

theorem theorem_4_1_aggregate_unique (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (i : Fin 2)
    (I I' : ℝ≥0 → Ω → ℝ) (Q Q' : Fin 2 → ℝ)
    (hIQ : IsMFE m P S x i I Q) (hIQ' : IsMFE m P S x i I' Q') : Q = Q' := by sorry

end MFIrrev.Equilibrium
