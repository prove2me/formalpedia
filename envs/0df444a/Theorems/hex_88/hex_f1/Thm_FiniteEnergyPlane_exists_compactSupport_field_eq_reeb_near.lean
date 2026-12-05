-- Prove2me | Theorems.hex_88.hex_f1.Thm_FiniteEnergyPlane_exists_compactSupport_field_eq_reeb_near
-- name    : FiniteEnergyPlane.exists_compactSupport_field_eq_reeb_near
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:07:51.622675+00:00
-- url     : https://prove2.me/theorems/88f129a1-7971-5d26-ae55-7cbef42cca19
-- title:
--   A compactly supported vector field equal to the Reeb field near a star-shaped level
-- statement:
--   Let $S=H^{-1}(1)\subset V=\mathbb{R}^{2n+2}$ be a strictly star-shaped level of a $C^\infty$ function $H$, with Liouville form $\lambda_0$ and Reeb field $R=X_H/\lambda_0(X_H)$, where $X_H=j_0\nabla H$. Then there is a vector field $X:V\to V$ such that
--
--   1. $X$ is $C^\infty$ and vanishes outside a compact set;
--   2. $dH(y)\,X(y)=0$ for every $y\in V$;
--   3. every $x\in S$ has a neighbourhood on which $X=R$ and $\lambda_0(X)=1$.
--
--   Such a field has a global flow which agrees with the Reeb flow of $\lambda_0|_S$ near $S$ and preserves every level of $H$.
--
--   **Formalization Note** $R$ is `reeb H`, $\lambda_0$ is `liouville`, and $S$ is `energySurface H`. Compact support is stated as the existence of a compact $K$ with $X(y)=0$ for $y\notin K$. Item 3 is stated with `∀ᶠ z in 𝓝 x`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 2.1 and Lemma 3.5

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- A compactly supported smooth vector field on `V n` that agrees with the Reeb field near a
strictly star-shaped level `S = H⁻¹(1)`: it is smooth, vanishes outside a compact set, is tangent
to every level of `H` (`dH(X) = 0` everywhere), and on a neighbourhood of each point of `S` it
equals `reeb H` and satisfies `λ₀(X) = 1`. -/
theorem exists_compactSupport_field_eq_reeb_near {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) :
    ∃ X : V n → V n, ContDiff ℝ ∞ X ∧ (∃ K : Set (V n), IsCompact K ∧ ∀ y, y ∉ K → X y = 0) ∧
      (∀ y, fderiv ℝ H y (X y) = 0) ∧
      ∀ x ∈ energySurface H, ∀ᶠ z in 𝓝 x, X z = reeb H z ∧ liouville z (X z) = 1 := by
  sorry

end FiniteEnergyPlane
