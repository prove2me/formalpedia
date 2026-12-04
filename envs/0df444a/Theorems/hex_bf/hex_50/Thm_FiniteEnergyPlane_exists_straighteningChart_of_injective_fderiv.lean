-- Prove2me | Theorems.hex_bf.hex_50.Thm_FiniteEnergyPlane_exists_straighteningChart_of_injective_fderiv
-- name    : FiniteEnergyPlane.exists_straighteningChart_of_injective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T00:39:54.081233+00:00
-- url     : https://prove2.me/theorems/bf50da5d-1daa-504e-9cd9-079c62f67d8e
-- title:
--   Local straightening chart for an immersion between finite-dimensional spaces
-- statement:
--   Let $E,F$ be finite-dimensional real vector spaces, $U\subset F$ open, $f:F\to E$ smooth on $U$, and $y_0\in U$ with $Df(y_0)$ injective. Then there exist an injective linear map $A:F\to E$, open sets $S,T\subset E$ with $Ay_0\in S$, and smooth maps $\Phi:S\to T$, $\Psi:T\to S$ inverse to each other, with $D\Phi(x)$ bijective for every $x\in S$, such that for every $y\in F$ with $Ay\in S$:
--   $$y\in U,\qquad \Phi(Ay)=f(y),\qquad D\Phi(Ay)\circ A=Df(y).$$
--
--   Role: a chart of the ambient space in which the image of an immersion near a point becomes a piece of a linear subspace, so that boundary conditions in an immersed submanifold become linear boundary conditions.
--
--   **Formalization Note** Smoothness is `ContDiffOn ℝ ∞` on `S` resp. `T`; "inverse to each other" is `MapsTo` in both directions together with `Ψ (Φ x) = x` on `S` and `Φ (Ψ x) = x` on `T`; derivatives are `fderiv ℝ`.
-- source:
--   Standard (inverse function theorem / change of variables)

import Mathlib

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Local straightening chart for an immersion. Let `E`, `F` be finite-dimensional real vector spaces,
`f : F → E` smooth on an open set `U`, and `y₀ ∈ U` with `Df(y₀)` injective. Then there are an injective
linear map `A : F → E`, open sets `S ∋ A y₀` and `T` of `E`, and smooth maps `Φ : S → T`, `Ψ : T → S`
inverse to each other, with `DΦ` bijective on `S`, such that whenever `A y ∈ S` one has `y ∈ U`,
`Φ (A y) = f y` and `DΦ(A y) ∘ A = Df(y)`. In particular `Ψ` maps the part of `f(U)` near `f(y₀)` that
comes from `A⁻¹(S)` into the linear subspace `A(F)`. -/
theorem exists_straighteningChart_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (U : Set F) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (y₀ : F) (hy₀ : y₀ ∈ U) (hinj : Function.Injective (fderiv ℝ f y₀)) :
    ∃ (A : F →L[ℝ] E) (Φ Ψ : E → E) (S T : Set E),
      Function.Injective A ∧ IsOpen S ∧ IsOpen T ∧ A y₀ ∈ S ∧
      ContDiffOn ℝ ∞ Φ S ∧ ContDiffOn ℝ ∞ Ψ T ∧ Set.MapsTo Φ S T ∧ Set.MapsTo Ψ T S ∧
      (∀ x ∈ S, Ψ (Φ x) = x) ∧ (∀ x ∈ T, Φ (Ψ x) = x) ∧
      (∀ x ∈ S, Function.Bijective (fderiv ℝ Φ x)) ∧
      ∀ y : F, A y ∈ S → y ∈ U ∧ Φ (A y) = f y ∧ (fderiv ℝ Φ (A y)).comp A = fderiv ℝ f y := by
  sorry

end FiniteEnergyPlane
