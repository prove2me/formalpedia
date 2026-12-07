-- Prove2me | Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
-- name    : FiniteEnergyPlane.contDiffOn_jtilde_of_contDiff
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:07:27.178196+00:00
-- url     : https://prove2.me/theorems/d8eafb4a-af2c-521f-88cb-0d816290b8a2
-- title:
--   Smoothness of the symplectization structure built from any smooth endomorphism field
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb R^{2n+2}$ be a strictly star-shaped level and let $K:\mathbb R^{2n+2}\to\mathrm{End}(\mathbb R^{2n+2})$ be any smooth field of linear maps (no compatibility with $\xi$ or $d\lambda_0$ is assumed). Then the symplectization structure $\tilde J_K$ (`Jtilde H K`), built from $K$ exactly as $\tilde J$ is built from a complex structure on $\xi$, is smooth on $\mathbb R^{2n+2}\setminus\{0\}$.
--
--   Role: makes `Jtilde` and its smoothness available for arbitrary smooth fields, such as the constant fields $0$ and $\mathrm{id}$, which are not complex structures on $\xi$; used in the Lemma 3.5 tree.
--
--   **Formalization Note**: smoothness is `ContDiffOn ℝ ∞ (Jtilde H K) {y | y ≠ 0}`; the hypothesis on $K$ is `ContDiff ℝ ∞ K`, and $S$ strictly star-shaped is `IsStrictlyStarShapedLevel H`.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2; H. Hofer, Invent. Math. 114 (1993), Section 3

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Smoothness of `J̃` for an arbitrary smooth field of endomorphisms. If `S = H⁻¹(1)` is strictly
star-shaped and `K : V n → (V n →L[ℝ] V n)` is smooth (no compatibility is assumed), then the
symplectization structure `Jtilde H K` is smooth on `V n \ {0}`. -/
theorem contDiffOn_jtilde_of_contDiff {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (K : V n → V n →L[ℝ] V n) (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (Jtilde H K) {y | y ≠ 0} := by
  sorry

end FiniteEnergyPlane
