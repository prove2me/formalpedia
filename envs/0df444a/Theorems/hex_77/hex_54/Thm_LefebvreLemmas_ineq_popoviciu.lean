-- Prove2me | Theorems.hex_77.hex_54.Thm_LefebvreLemmas_ineq_popoviciu
-- name    : LefebvreLemmas.ineq_popoviciu
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:05.605779+00:00
-- url     : https://prove2.me/theorems/7754fe48-60a9-538c-b83d-5a586687459c
-- title:
--   Popoviciu
-- statement:
--   Let $f : \mathbb{R} \to \mathbb{R}$ be convex. For all reals $x, y, z$,
--   $$2\left[f\Big(\tfrac{x+y}{2}\Big) + f\Big(\tfrac{y+z}{2}\Big) + f\Big(\tfrac{z+x}{2}\Big)\right] \le f(x) + f(y) + f(z) + 3 f\Big(\tfrac{x+y+z}{3}\Big).$$
--   (Popoviciu's inequality.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   T. Popoviciu, Sur certaines inegalites qui caracterisent les fonctions convexes, An. Sti. Univ. Al. I. Cuza Iasi Sect. I a Mat. 11 (1965), 155-164 (Popoviciu's inequality).

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_popoviciu (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (x y z : ℝ) :
    2 * (f ((x + y) / 2) + f ((y + z) / 2) + f ((z + x) / 2)) ≤
      f x + f y + f z + 3 * f ((x + y + z) / 3) := by sorry

end LefebvreLemmas
