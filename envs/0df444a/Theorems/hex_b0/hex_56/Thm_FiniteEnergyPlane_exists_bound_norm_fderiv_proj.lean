-- Prove2me | Theorems.hex_b0.hex_56.Thm_FiniteEnergyPlane_exists_bound_norm_fderiv_proj
-- name    : FiniteEnergyPlane.exists_bound_norm_fderiv_proj
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T20:39:23.230121+00:00
-- url     : https://prove2.me/theorems/b0568715-3ef5-535b-8401-9a402dfed00a
-- title:
--   The derivative of the radial projection is bounded on closed annuli
-- statement:
--   Let $H:\mathbb{R}^{2n+2}\to\mathbb{R}$ define a strictly star-shaped level $S=H^{-1}(1)$ and let $\mathrm{proj}_H:y\mapsto r(y)\,y$ be the radial projection to $S$. For all $0<a$ and $b$ there is $N$ with $\|D\,\mathrm{proj}_H(y)\|\le N$ whenever $a\le\|y\|\le b$.
--
--   Role: uniform control of the radial projection away from the origin, for estimates uniform over families of points or charts. Used for the estimates on the zero section of graph charts in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the level is `IsStrictlyStarShapedLevel H`, the projection is `proj H` and its derivative `fderiv ℝ (proj H) y` (with the operator norm); $\|y\|$ is the norm of `V n`.
-- source:
--   Standard (radial projection to a star-shaped hypersurface)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric Set

/-- The derivative of the radial projection to a strictly star-shaped level is bounded on every
closed annulus `a ≤ ‖y‖ ≤ b` with `a > 0`. -/
theorem exists_bound_norm_fderiv_proj {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (a b : ℝ) (ha : 0 < a) :
    ∃ N : ℝ, ∀ y : V n, a ≤ ‖y‖ → ‖y‖ ≤ b → ‖fderiv ℝ (proj H) y‖ ≤ N := by
  sorry

end FiniteEnergyPlane
