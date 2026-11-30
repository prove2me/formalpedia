-- Prove2me | Theorems.hex_d5.hex_db.Thm_FiniteEnergyPlane_exists_norm_le_mul_norm_snd_of_eq_zero
-- name    : FiniteEnergyPlane.exists_norm_le_mul_norm_snd_of_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:21:39.04531+00:00
-- url     : https://prove2.me/theorems/d5dbe0f9-d462-5a99-ac35-9c930e2e53b3
-- title:
--   Local linear bound for a $C^1$ map vanishing on $E \times \{0\}$
-- statement:
--   Let $E$, $F$, $X$ be real normed spaces, $U \subseteq E \times F$ open, and $f : E \times F \to X$ of class $C^1$ on $U$ with $f(x, 0) = 0$ whenever $(x, 0) \in U$. Then for every $x_0$ with $(x_0, 0) \in U$ there are $r > 0$ and $M$ such that $\|f(x, z)\| \le M \|z\|$ for all $(x, z)$ in the ball of radius $r$ about $(x_0, 0)$.
--
--   **Role.** A map that vanishes on a coordinate subspace is locally $O(\text{distance to it})$; this is the usual way to turn "a quantity vanishes along a submanifold" into a pointwise linear estimate in normal coordinates.
--
--   **Formalization Note** The ball is taken for the product (max) norm on `E × F`.
-- source:
--   Standard calculus/topology lemma; used in the setting of H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Theorem 4.4

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `C¹` map on an open subset of a product `E × F` that vanishes on `E × {0}` is bounded near a
point `(x₀, 0)` by a multiple of the norm of the second coordinate. -/
theorem exists_norm_le_mul_norm_snd_of_eq_zero {E F X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (f : E × F → X) (U : Set (E × F)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (h0 : ∀ x : E, (x, (0 : F)) ∈ U → f (x, 0) = 0) (x₀ : E) (hx₀ : (x₀, (0 : F)) ∈ U) :
    ∃ r > 0, ∃ M : ℝ, ∀ q ∈ ball (x₀, (0 : F)) r, ‖f q‖ ≤ M * ‖q.2‖ := by
  sorry

end FiniteEnergyPlane
