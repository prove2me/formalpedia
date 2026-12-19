-- Prove2me | Theorems.hex_70.hex_f1.Thm_FiniteEnergyPlane_exists_abs_integral_liouville_sub_period_le
-- name    : FiniteEnergyPlane.exists_abs_integral_liouville_sub_period_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T08:00:20.026791+00:00
-- url     : https://prove2.me/theorems/70f11621-35da-5147-abae-66fb1e8f3f31
-- title:
--   Action of loops near a nondegenerate periodic Reeb orbit
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be strictly star-shaped with Liouville form $\lambda$ and Reeb field $R$, and $P=(x,T)$ a nondegenerate periodic Reeb orbit ($T$ need not be the least period). There are $\theta>0$ and $C>0$ such that, for every $c\in\mathbb R$ and every $C^1$, $1$-periodic $\gamma:\mathbb R\to S$ with
--   $$\|\gamma(t)-x(Tt+c)\|\le\theta,\qquad \|\gamma'(t)-T\,R(x(Tt+c))\|\le\theta\qquad(t\in\mathbb R),$$
--   one has
--   $$\Big|\int_0^1\lambda_{\gamma}(\gamma')\,dt-T\Big|\le C\int_0^1\|\pi\gamma'\|^2\,dt,\qquad \pi v=v-\lambda(v)R.$$
--
--   **Role.** A quadratic comparison of the action of a loop with the period of a nearby nondegenerate orbit, with constants depending only on $H$ and $P$. No almost complex structure or curve is involved.
--
--   **Formalization note.** $\gamma'$ is a separate function with `HasDerivAt γ (γ' t) t`; $\pi$ is `piXi`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory (1999), Section 11; H. Hofer, K. Wysocki, E. Zehnder, Finite energy cylinders of small area, Ergodic Theory Dynam. Systems 22 (2002)

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- Let `P = (x, T)` be a nondegenerate periodic Reeb orbit on a strictly star-shaped level. There are
`θ, C > 0` such that every `C¹`, `1`-periodic loop `γ` in `S` that is `θ`-close in `C¹` to `t ↦ x(Tt + c)` for some
`c` satisfies `|∫₀¹ λ(γ') - T| ≤ C ∫₀¹ ‖π γ'‖²`, where `π v = v - λ(v) R` is the projection onto `ξ`. -/
theorem exists_abs_integral_liouville_sub_period_le {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (γ γ' : ℝ → V n) (c : ℝ),
      (∀ t, HasDerivAt γ (γ' t) t) → Continuous γ' → Function.Periodic γ 1 →
      (∀ t, H (γ t) = 1) →
      (∀ t, ‖γ t - P.x (P.T * t + c)‖ ≤ θ ∧
        ‖γ' t - P.T • reeb H (P.x (P.T * t + c))‖ ≤ θ) →
      |(∫ t in (0:ℝ)..1, liouville (γ t) (γ' t)) - P.T| ≤
        C * ∫ t in (0:ℝ)..1, ‖piXi H (γ t) (γ' t)‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
