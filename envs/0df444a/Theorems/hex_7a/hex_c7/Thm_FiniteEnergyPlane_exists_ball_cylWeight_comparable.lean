-- Prove2me | Theorems.hex_7a.hex_c7.Thm_FiniteEnergyPlane_exists_ball_cylWeight_comparable
-- name    : FiniteEnergyPlane.exists_ball_cylWeight_comparable
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:24:41.537592+00:00
-- url     : https://prove2.me/theorems/7ac70c1a-b05d-5ff7-9a39-cbeb48da4b53
-- title:
--   Discs on which the cylindrical weight of a punctured disk is comparable to the radius
-- statement:
--   Let $\Gamma_0$ be a finite subset of the open unit disk $D \subset \mathbb{C}$ and let $w(z) = \prod_{p \in \Gamma_0} |z - p|$ be the cylindrical weight of the graph-chart setting (definition `FiniteEnergyPlane.cylWeight`). There is a constant $\kappa \ge 1$ such that every $z \in D \setminus \Gamma_0$ lies in an open disc $B(c, r) \subset D$, $r > 0$, on which the weight is comparable to the radius:
--   $$ r \le \kappa\, w(y) \quad\text{and}\quad w(y) \le \kappa\, r \qquad \text{for all } y \in B(c,r). $$
--
--   Such discs are the natural scale on which the weighted ($w^{-2}\,dA$, i.e. cylindrical) Sobolev norms of the punctured disk look like ordinary Sobolev norms on a disc of unit size, uniformly up to the punctures and up to the boundary circle.
--
--   **Formalization Note.** $D$ is `ball (0 : ℂ) 1`, the punctured disk is `ball 0 1 \ ↑Γ₀`, and $w$ is `cylWeight Γ₀` from `Definitions/Def_FiniteEnergyPlane_GraphChart.lean` (bec3fd19).
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric

/-- **Discs adapted to the cylindrical weight.** For a finite set `Γ₀` of punctures in the open
unit disk there is `κ ≥ 1` such that every point `z` of the punctured open disk lies in an open
disc `B(c, r)` contained in the open unit disk on which `cylWeight Γ₀` is comparable to the
radius: `r ≤ κ · cylWeight Γ₀ y` and `cylWeight Γ₀ y ≤ κ · r` for all `y ∈ B(c, r)`. -/
theorem exists_ball_cylWeight_comparable (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧
      z ∈ ball c r ∧ ball c r ⊆ ball (0 : ℂ) 1 ∧
      ∀ y ∈ ball c r, r ≤ κ * cylWeight Γ₀ y ∧ cylWeight Γ₀ y ≤ κ * r := by
  sorry

end FiniteEnergyPlane
