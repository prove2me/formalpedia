-- Prove2me | Theorems.hex_78.hex_12.Thm_FiniteEnergyPlane_exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate
-- name    : FiniteEnergyPlane.exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:39:53.935533+00:00
-- url     : https://prove2.me/theorems/7812c4d9-f505-5da6-aeb9-16ec7d9b646e
-- title:
--   Distance to a nondegenerate orbit and period defect are controlled by the return displacement
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped with Liouville form $\lambda$ and Reeb field $R$, and let $P=(x,T)$ be a nondegenerate periodic Reeb orbit. Let $\Phi$ be a smooth flow on $\mathbb R^{2n+2}$ with $H\circ\Phi_t=H$ that restricts to the Reeb flow on $S$ and satisfies $\lambda_{\Phi_t(y)}(D\Phi_t(y)v)=\lambda_y(v)$ for $y\in S$, $v\in T_yS$. Put $x_0=x(0)$. There are $\rho>0$ and $C_1\ge0$ such that for all $y\in S$ and $A\in\mathbb R$ with $\|y-x_0\|\le\rho$, $|A-T|\le\rho$, $\lambda_{x_0}(y)=0$:
--   $$\|y-x_0\|+|A-T|\le C_1\|\Phi_{-A}(y)-y\|,$$
--   $$\big|\lambda_{x_0}(\Phi_{-A}(y)-y)+(A-T)\big|\le C_1\big(\|y-x_0\|+|A-T|\big)^2.$$
--
--   **Role.** A quantitative form of nondegeneracy for nearly closed trajectories, of use in comparing actions of loops with the period.
--
--   **Formalization note.** The flow is an explicit argument; such flows exist by `exists_reebFlow`. The condition $\lambda_{x_0}(y)=0$ fixes the phase along the orbit.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

/-- Let `Φ` be a smooth flow on `ℝ^{2n+2}` that preserves `H`, restricts to the Reeb flow on the strictly star-shaped
level `S = {H = 1}`, and preserves `λ` on tangent vectors of `S`. Let `P = (x, T)` be a nondegenerate periodic Reeb orbit.
There are `ρ > 0` and `C₁ ≥ 0` such that for `y ∈ S` and `A` with `‖y - x(0)‖ ≤ ρ`, `|A - T| ≤ ρ` and `λ_{x(0)}(y) = 0`,
both `‖y - x(0)‖ + |A - T| ≤ C₁ ‖Φ_{-A}(y) - y‖` and
`|λ_{x(0)}(Φ_{-A}(y) - y) + (A - T)| ≤ C₁ (‖y - x(0)‖ + |A - T|)²` hold. -/
theorem exists_norm_sub_add_abs_sub_period_le_of_isNondegenerate {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H)
    (hP : P.IsNondegenerate) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hR : ∀ t, ∀ x ∈ energySurface H, HasDerivAt (fun s => Φ s x) (reeb H (Φ t x)) t)
    (hlam : ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (y : V n) (A : ℝ), H y = 1 → ‖y - P.x 0‖ ≤ ρ →
      |A - P.T| ≤ ρ → liouville (P.x 0) y = 0 →
      ‖y - P.x 0‖ + |A - P.T| ≤ C₁ * ‖Φ (-A) y - y‖ ∧
      |liouville (P.x 0) (Φ (-A) y - y) + (A - P.T)| ≤ C₁ * (‖y - P.x 0‖ + |A - P.T|) ^ 2 := by
  sorry

end FiniteEnergyPlane
