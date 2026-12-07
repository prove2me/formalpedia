-- Prove2me | Theorems.hex_49.hex_41.Thm_FiniteEnergyPlane_exists_supBounded_linearFunctionals_of_linearIndependent
-- name    : FiniteEnergyPlane.exists_supBounded_linearFunctionals_of_linearIndependent
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:52:10.631827+00:00
-- url     : https://prove2.me/theorems/4941cf04-2d76-589f-9c7f-c30113174fd7
-- title:
--   Sup-bounded linear functionals adapted to four maps, three of them independent
-- statement:
--   Let $E$ be a real normed space, $\alpha$ a type, $S\subseteq\alpha$ and $f_0,f_1,f_2,f_3:\alpha\to E$ such that $f_0,f_1,f_2$ are linearly independent over $\mathbb{R}$ as maps on $S$: if $a\in\mathbb{R}^3$ and $\sum_{j<3}a_jf_j=0$ on $S$, then $a=0$.
--
--   Then there are $C\in\mathbb{R}$ and real linear functionals $\ell_0,\dots,\ell_3$ on the space of all maps $\alpha\to E$ such that
--   1. $|\ell_i(h)|\le C\,b$ whenever $|h(z)|\le b$ for all $z\in S$;
--   2. the $3\times3$ matrix $\big(\ell_i(f_j)\big)_{i,j<3}$ is invertible;
--   3. if $a\in\mathbb{R}^4$ and $\ell_i\big(\sum_ja_jf_j\big)=0$ for $i=0,\dots,3$, then $\sum_ja_jf_j=0$ on $S$.
--
--   Role: a finite-dimensional choice of coordinates used in `FiniteEnergyPlane.exists_linearFunctionals_eq_of_isEmbeddedHoloDisk`.
--
--   **Formalization Note** The functionals are `ℓ : Fin 4 → (α → E) →ₗ[ℝ] ℝ`, linear on all maps, not only on continuous ones. Independence is `∀ a : Fin 3 → ℝ, (∀ z ∈ S, ∑ j, a j • f (Fin.castSucc j) z = 0) → a = 0`; item 2 is `det ≠ 0` of `Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (f (Fin.castSucc j))`.
-- source:
--   Elementary linear algebra

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FiniteEnergyPlane

/-- Let `E` be a real normed space, `S` a set and `f₀, …, f₃ : α → E` maps such that `f₀, f₁, f₂`
are linearly independent over `ℝ` as maps on `S`. Then there are four real linear functionals
`ℓ₀, …, ℓ₃` on maps `α → E`, bounded by `C` times the supremum norm on `S`, such that the `3 × 3` matrix
`ℓᵢ fⱼ` (`i, j < 3`) is invertible and such that a real linear combination of `f₀, …, f₃` on which all
four functionals vanish vanishes on `S`. -/
theorem exists_supBounded_linearFunctionals_of_linearIndependent {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set α) (f : Fin 4 → α → E)
    (hf : ∀ a : Fin 3 → ℝ, (∀ z ∈ S, ∑ j, a j • f (Fin.castSucc j) z = 0) → a = 0) :
    ∃ (C : ℝ) (ℓ : Fin 4 → (α → E) →ₗ[ℝ] ℝ),
      (∀ i (h : α → E) (b : ℝ), (∀ z ∈ S, ‖h z‖ ≤ b) → |ℓ i h| ≤ C * b) ∧
      (Matrix.of fun i j : Fin 3 => ℓ (Fin.castSucc i) (f (Fin.castSucc j))).det ≠ 0 ∧
      ∀ a : Fin 4 → ℝ, (∀ i, ℓ i (∑ j, a j • f j) = 0) → ∀ z ∈ S, ∑ j, a j • f j z = 0 := by
  sorry

end FiniteEnergyPlane
