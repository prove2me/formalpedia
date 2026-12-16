-- Prove2me | Theorems.hex_d9.hex_fe.Thm_FiniteEnergyPlane_contDiffOn_jtilde_param
-- name    : FiniteEnergyPlane.contDiffOn_jtilde_param
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T10:37:27.668337+00:00
-- url     : https://prove2.me/theorems/d9fe9e6e-d582-54b3-9be9-e8006a18ed83
-- title:
--   Joint smoothness of the symplectization structure in a parameter
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^{2n+2}$ be a strictly star-shaped level, $\Lambda$ a real normed space and $J:\Lambda\times\mathbb{R}^{2n+2}\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^{2n+2})$, $(p,y)\mapsto J_p(y)$, smooth (no compatibility is assumed). For each $p$ let $\tilde J_p$ be the symplectization structure on $\mathbb{R}^{2n+2}\setminus\{0\}$ built from $J_p$ (the `Jtilde` of the setting: $\tilde J_p$ maps the radial field to the lifted Reeb field and agrees with $J_p$ at the radial projection on the lifted contact planes). Then
--   $$(p,y)\mapsto\tilde J_p(y)$$
--   is smooth on $\Lambda\times(\mathbb{R}^{2n+2}\setminus\{0\})$.
--
--   Role: smooth dependence of the symplectization almost complex structure on a parameter, as needed for parametric Fredholm theory (e.g. Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)).
--
--   **Formalization Note**: smoothness is `ContDiffOn ℝ ∞ (fun q : Λ × V n => Jtilde H (J q.1) q.2) (univ ×ˢ {y | y ≠ 0})`; the hypothesis is `ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)`, and $S$ strictly star-shaped is `IsStrictlyStarShapedLevel H`.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2; H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Set
open scoped ContDiff

/-- Joint smoothness of `J̃` in a parameter. If `S = H⁻¹(1)` is strictly star-shaped and
`(p, y) ↦ J p y` is smooth on `Λ × V n` (no compatibility is assumed), then
`(p, y) ↦ J̃_{J p}(y) = Jtilde H (J p) y` is smooth on `Λ × (V n \ {0})`. -/
theorem contDiffOn_jtilde_param {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V n → V n →L[ℝ] V n)
    (hJ : ContDiff ℝ ∞ (fun q : Λ × V n => J q.1 q.2)) :
    ContDiffOn ℝ ∞ (fun q : Λ × V n => Jtilde H (J q.1) q.2) (univ ×ˢ {y | y ≠ 0}) := by
  sorry

end FiniteEnergyPlane
