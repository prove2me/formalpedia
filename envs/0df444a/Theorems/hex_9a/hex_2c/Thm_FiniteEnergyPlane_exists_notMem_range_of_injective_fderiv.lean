-- Prove2me | Theorems.hex_9a.hex_2c.Thm_FiniteEnergyPlane_exists_notMem_range_of_injective_fderiv
-- name    : FiniteEnergyPlane.exists_notMem_range_of_injective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:48:48.911571+00:00
-- url     : https://prove2.me/theorems/9a2cc88d-7caf-5657-ad89-eef61472c4f3
-- title:
--   An immersed surface piece is not contained in the range of a C¹ curve
-- statement:
--   Let $E$ be a finite-dimensional real normed space, let $\gamma:\mathbb{R}\to E$ be of class $C^1$, and let $f:\mathbb{C}\to E$ be of class $C^1$ near a point $z$ with injective real derivative $Df(z)$. Then every neighbourhood $O$ of $z$ contains a point $y$ with
--   $$f(y)\notin\gamma(\mathbb{R}).$$
--
--   Role: a parametrized surface piece is not contained in a curve; used to discard the points whose image lies on the image of a boundary loop.
--
--   **Formalization Note** The hypotheses are `ContDiff ℝ 1 γ`, `ContDiffAt ℝ 1 f z`, `Function.Injective (fderiv ℝ f z)` and `O ∈ 𝓝 z`; the conclusion is `∃ y ∈ O, f y ∉ Set.range γ`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Theorem 1.14

import Mathlib

namespace FiniteEnergyPlane

open Metric Filter Topology

/-- Near a point where its derivative is injective, a `C¹` map `ℂ → E` is not contained in the
range of a `C¹` curve: every neighbourhood contains a point mapped outside that range. -/
theorem exists_notMem_range_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℂ → E) (γ : ℝ → E) (hγ : ContDiff ℝ 1 γ)
    (z : ℂ) (hf : ContDiffAt ℝ 1 f z) (hinj : Function.Injective (fderiv ℝ f z))
    (O : Set ℂ) (hO : O ∈ 𝓝 z) : ∃ y ∈ O, f y ∉ Set.range γ := by
  sorry

end FiniteEnergyPlane
