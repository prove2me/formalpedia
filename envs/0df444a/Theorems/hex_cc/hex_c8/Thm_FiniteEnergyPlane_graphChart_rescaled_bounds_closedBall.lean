-- Prove2me | Theorems.hex_cc.hex_c8.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_closedBall
-- name    : FiniteEnergyPlane.graphChart_rescaled_bounds_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T15:16:35.574341+00:00
-- url     : https://prove2.me/theorems/ccc8934a-b2dd-540a-b21f-5a893c4eb45a
-- title:
--   Bounded geometry of a graph chart over the whole punctured disk at the scale of the weight
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^4$ be strictly star-shaped and let $\Phi:\mathbb C\times\mathbb C\to\mathbb R^4$ be a graph chart of width $c$ around the punctured disk $(\Gamma_0,u_0)$, with $\Gamma_0$ a finite subset of the open unit disk. Put $w(z)=\prod_{q\in\Gamma_0}|z-q|$ and, for $z\in\bar D\setminus\Gamma_0$,
--   $$\Phi_z(x,y)=\frac{1}{|\Phi(z,0)|}\,\Phi(z+w(z)x,\;y).$$
--
--   There is $r\in(0,c]$ and, for every $n$, a constant $C\ge1$ such that for all $z\in\bar D\setminus\Gamma_0$ and all $q=(x,y)\in\mathbb C\times\mathbb C$ with $|x|,|y|<r$:
--
--   - $z+w(z)x\notin\Gamma_0$, $\Phi$ is smooth at $(z+w(z)x,y)$ and $\Phi_z$ is smooth at $q$;
--   - $\|D^k\Phi_z(q)\|\le C$ for $k\le n$;
--   - $|v|\le C\,|D\Phi_z(q)v|$ for all $v$.
--
--   Role: uniform control of the tubular chart in the cylindrical metric, up to the punctures and the boundary circle. Used for `FiniteEnergyPlane.exists_graph_param_of_close_graphChart`.
--
--   **Formalization Note** $\mathbb C\times\mathbb C$ carries the maximum norm. $r$ does not depend on $n$. `IsGraphChart` provides $\Phi$ on a disk of radius $R>1$, so boundary points are covered.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: bounded geometry of a graph chart over the whole punctured disk. Let `Φ`
be a graph chart of width `c` around `(Γ₀, u₀)`, `w = cylWeight Γ₀`, and for `z` in the closed unit disk minus `Γ₀` put
`Φ_z (q) = ‖Φ (z, 0)‖⁻¹ • Φ (z + w(z) q.1, q.2)`. There is `r ∈ (0, c]` and, for every order `n`, a constant `C ≥ 1` such that for all
such `z` and all `q` with `‖q‖ < r`: `z + w(z) q.1 ∉ Γ₀`, `Φ` is smooth at `(z + w(z) q.1, q.2)`, `Φ_z` is smooth at `q`, its
derivatives of order at most `n` at `q` are bounded by `C`, and `‖v‖ ≤ C ‖DΦ_z (q) v‖`. -/
theorem graphChart_rescaled_bounds_closedBall (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (e : ℂ → V 1) (ρ : ℝ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (c : ℝ)
    (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, r ≤ c ∧ ∀ n : ℕ, ∃ C ≥ 1, ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ∀ q ∈ ball (0 : ℂ × ℂ) r,
        z + (cylWeight Γ₀ z : ℂ) * q.1 ∉ (Γ₀ : Set ℂ) ∧
        ContDiffAt ℝ ∞ Φ (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2) ∧
        ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q ∧
        (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q‖ ≤ C) ∧
        ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q v‖ := by
  sorry

end FiniteEnergyPlane
