-- Prove2me | Theorems.hex_d3.hex_f5.Thm_WhitneyEmbedding_residual_regular_value_of_equidim
-- name    : WhitneyEmbedding.residual_regular_value_of_equidim
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:11:59.756131+00:00
-- url     : https://prove2.me/theorems/d3f53d3a-abbf-5cf6-b81b-afde8b714049
-- title:
--   Sard's theorem, equidimensional Baire form: regular values of a $C^1$ map $E\supseteq U\to E$ are residual
-- statement:
--   Let $E$ be a finite-dimensional real normed space, let $U\subseteq E$ be open, and let $f:E\to E$ be of class $C^1$ on $U$. A point $z\in U$ is **critical** if $df(z):E\to E$ is not surjective, and $y\in E$ is a **regular value** if no critical point is mapped to $y$.
--
--   Then the regular values form a **residual** set: the set of critical values
--   $$f\bigl(\{z\in U:\ df(z)\ \text{is not surjective}\}\bigr)$$
--   is meagre in $E$.
--
--   This is the equidimensional case of Sard's theorem in Baire-category form. The critical values have Lebesgue measure zero. Moreover the critical set is relatively closed in $U$ and $U$ is $\sigma$-compact, so the critical values form a countable union of compact null sets, each of which is closed and nowhere dense.
--
--   **Formalization note.** Genericity is expressed with Mathlib's filter `residual`.
-- source:
--   A. Sard, The measure of the critical values of differentiable maps, Bull. AMS 48 (1942), pp. 883-890, equidimensional case; see J. Milnor, Topology from the Differentiable Viewpoint, §2-3. In Mathlib the measure statement is MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (Mathlib.MeasureTheory.Function.Jacobian).

import Mathlib
open Function Filter Module Set Topology

theorem WhitneyEmbedding.residual_regular_value_of_equidim
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ∀ᶠ y in residual E, ∀ z ∈ U, f z = y → Surjective (fderiv ℝ f z) := by sorry
