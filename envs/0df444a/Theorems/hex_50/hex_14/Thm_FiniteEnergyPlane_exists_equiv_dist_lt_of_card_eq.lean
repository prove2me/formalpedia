-- Prove2me | Theorems.hex_50.hex_14.Thm_FiniteEnergyPlane_exists_equiv_dist_lt_of_card_eq
-- name    : FiniteEnergyPlane.exists_equiv_dist_lt_of_card_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T17:08:42.977097+00:00
-- url     : https://prove2.me/theorems/50145b41-88d3-5a98-842a-3703ef3dcd0e
-- title:
--   Matching two finite sets of equal size by a small bijection
-- statement:
--   Let $A,A_0$ be finite subsets of a metric space with $|A|=|A_0|$, and let $\delta\in\mathbb R$. Suppose distinct points of $A_0$ are at distance at least $2\delta$, every point of $A$ lies within distance $<\delta$ of some point of $A_0$, and every point of $A_0$ lies within distance $<\delta$ of some point of $A$. Then there is a bijection $\sigma:A\to A_0$ with $d(x,\sigma(x))<\delta$ for all $x\in A$; moreover $\sigma(x)$ is the only point of $A_0$ at distance $<\delta$ from $x$.
--
--   Role: matches the punctures of a configuration with those of a nearby configuration having the same number of points.
--
--   **Formalization Note** `A A₀ : Finset X`, `X` a `MetricSpace`; the bijection is `σ : A ≃ A₀` between the Finsets coerced to types.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.15 and Section 11

import Mathlib

namespace FiniteEnergyPlane

/-- Matching two finite sets of equal size. Let `A, A₀` be finite subsets of a metric space with
the same cardinality, distinct points of `A₀` at distance at least `2δ`, every point of `A` within
`δ` of a point of `A₀`, and every point of `A₀` within `δ` of a point of `A`. Then some bijection
`σ : A ≃ A₀` moves every point by less than `δ`, and `σ x` is the only point of `A₀` within `δ`
of `x`. -/
theorem exists_equiv_dist_lt_of_card_eq {X : Type*} [MetricSpace X] (A A₀ : Finset X) (δ : ℝ)
    (hcard : A.card = A₀.card) (hsep : ∀ x ∈ A₀, ∀ y ∈ A₀, x ≠ y → 2 * δ ≤ dist x y)
    (h₁ : ∀ x ∈ A, ∃ y ∈ A₀, dist x y < δ) (h₂ : ∀ y ∈ A₀, ∃ x ∈ A, dist x y < δ) :
    ∃ σ : A ≃ A₀, ∀ x : A, dist (x : X) (σ x : X) < δ ∧
      ∀ y ∈ A₀, dist (x : X) y < δ → y = σ x := by
  sorry

end FiniteEnergyPlane
