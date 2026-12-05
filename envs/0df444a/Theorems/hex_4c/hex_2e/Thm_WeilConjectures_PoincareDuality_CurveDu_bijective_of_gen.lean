-- Prove2me | Theorems.hex_4c.hex_2e.Thm_WeilConjectures_PoincareDuality_CurveDu_bijective_of_gen
-- name    : WeilConjectures.PoincareDuality.CurveDu.bijective_of_gen
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T20:08:24.939071+00:00
-- url     : https://prove2.me/theorems/4c2e87ab-849e-59f7-837b-b9d3ace22f12
-- title:
--   A homomorphism between groups of order $n$ hitting an element of order divisible by $n$ is bijective
-- statement:
--   Let $D:A\to H$ be a homomorphism of abelian groups with $|A|=|H|=n\neq0$, and $y_0\in A$ such that $k\cdot D(y_0)=0$ implies $n\mid k$ for every $k\in\mathbb Z$. Then $D$ is bijective.
-- source:
--   Auxiliary step, of this formalization, in the proof of “Duality inputs transported along a finite étale cover”; no specific literature source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.CurveDu.bijective_of_gen {A H : Type*} [AddCommGroup A] [AddCommGroup H] (Dm : A →+ H) (n : ℕ)
    (hn : n ≠ 0) (hA : Nat.card A = n) (hH : Nat.card H = n) (y₀ : A)
    (hk : ∀ k : ℤ, k • Dm y₀ = 0 → (n : ℤ) ∣ k) : Function.Bijective Dm := by sorry
