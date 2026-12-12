-- Prove2me | Theorems.hex_b1.hex_48.Thm_FiniteEnergyPlane_separableSpace_lp_two
-- name    : FiniteEnergyPlane.separableSpace_lp_two
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T10:58:05.885261+00:00
-- url     : https://prove2.me/theorems/b14879ce-c7c3-5422-a03d-9a247345646c
-- title:
--   The real sequence space l^2 over a countable index set is separable
-- statement:
--   Let $I$ be a countable set. The real Hilbert space $\ell^2(I)=\{p:I\to\mathbb{R} : \sum_i p_i^2<\infty\}$ is separable: it has a countable dense subset.
--
--   This makes $\ell^2(I)$ available as a separable Banach parameter space, as required for Sard–Smale type genericity arguments over parameter families.
--
--   **Formalization Note.** $\ell^2(I)$ is Mathlib's `lp (fun _ : I => ℝ) 2`; separability is `TopologicalSpace.SeparableSpace`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Mathlib

namespace FiniteEnergyPlane

/-- The real Hilbert sequence space `ℓ²(I)` over a countable index set `I` is separable. -/
theorem separableSpace_lp_two (I : Type) [Countable I] :
    TopologicalSpace.SeparableSpace (lp (fun _ : I => ℝ) 2) := by
  sorry

end FiniteEnergyPlane
