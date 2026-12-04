-- Prove2me | Theorems.hex_56.hex_85.Thm_LefebvreLemmas_geo_convex_two_point_majorization
-- name    : LefebvreLemmas.geo_convex_two_point_majorization
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:00.93162+00:00
-- url     : https://prove2.me/theorems/5685ee04-4117-5d8c-94cc-fd74a075c35d
-- title:
--   Convex two point majorization
-- statement:
--   Let $f$ be convex on $[a,b]$ and let $x,y\in[a,b]$ with $x+y=a+b$. Then
--   $$f(x)+f(y)\le f(a)+f(b).$$
--   This is the case $n=2$ of Karamata's majorization inequality: $(a,b)$ majorizes $(x,y)$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (case n = 2 of Karamata's majorization inequality, J. Karamata 1932).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Two-point majorization (Karamata for `n = 2`): if `f` is convex on `[a, b]` and `x, y ∈ [a, b]` with `x + y = a + b`, then `f x + f y ≤ f a + f b`. -/
theorem geo_convex_two_point_majorization {f : ℝ → ℝ} {a b x y : ℝ}
    (hf : ConvexOn ℝ (Set.Icc a b) f) (hax : a ≤ x) (hxb : x ≤ b) (hay : a ≤ y) (hyb : y ≤ b)
    (hs : x + y = a + b) : f x + f y ≤ f a + f b := by
  sorry

end LefebvreLemmas
