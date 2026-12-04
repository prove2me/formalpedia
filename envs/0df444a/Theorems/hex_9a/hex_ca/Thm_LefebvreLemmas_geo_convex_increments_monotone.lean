-- Prove2me | Theorems.hex_9a.hex_ca.Thm_LefebvreLemmas_geo_convex_increments_monotone
-- name    : LefebvreLemmas.geo_convex_increments_monotone
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:57.752493+00:00
-- url     : https://prove2.me/theorems/9acac734-32ec-5b25-8454-58a36eab2a8b
-- title:
--   Convex increments monotone
-- statement:
--   Let $f:\mathbb R\to\mathbb R$ be convex. Then for all $x\le y$ and $h\ge0$,
--   $$f(x+h)-f(x)\le f(y+h)-f(y).$$
--   (The pair $(x,\,y+h)$ majorizes $(x+h,\,y)$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (monotonicity of the increments of a convex function, cf. Hardy–Littlewood–Pólya, Inequalities).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Increments of a convex function are nondecreasing: if `f : ℝ → ℝ` is convex, `x ≤ y` and `h ≥ 0`, then `f (x + h) - f x ≤ f (y + h) - f y`. -/
theorem geo_convex_increments_monotone {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y h : ℝ} (hxy : x ≤ y) (hh : 0 ≤ h) :
    f (x + h) - f x ≤ f (y + h) - f y := by
  sorry

end LefebvreLemmas
