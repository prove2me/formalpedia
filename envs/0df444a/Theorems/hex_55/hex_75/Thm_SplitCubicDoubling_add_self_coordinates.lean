-- Prove2me | Theorems.hex_55.hex_75.Thm_SplitCubicDoubling_add_self_coordinates
-- name    : SplitCubicDoubling.add_self_coordinates
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:24:46.460948+00:00
-- url     : https://prove2.me/theorems/55753b88-ea69-5f0c-8de8-c78a10ebaabb
-- title:
--   Explicit squares in the doubled abscissa of a split Weierstrass cubic
-- statement:
--   Let $F$ be a field of characteristic different from two and let $P=(x,y)$ satisfy $y^2=(x+a)(x+b)(x+c)$ with $y\ne 0$. In the affine Weierstrass point addition law, $P+P$ is an affine point $(x_2,y_2)$, and
--   $$
--   x_2+a=\left(\frac{(x+a)^2-(b-a)(c-a)}{2y}\right)^2.
--   $$
--   The same identity holds with $b$ or $c$ in place of $a$, with the other two parameters occupying the remaining slots. This statement applies to the nonsingular locus even if the three supplied roots are not distinct.
-- source:
--   Lean handoff P5, abstract split-cubic duplication lemma. Classical affine addition formula formalized in Mathlib, WeierstrassCurve.Affine.Point.add_self_of_Y_ne.

import Mathlib

theorem SplitCubicDoubling.add_self_coordinates {F : Type*} [Field F] [DecidableEq F]
    (a b c x y : F) (hchar : (2 : F) ≠ 0) (hy : y ≠ 0)
    (h : y ^ 2 = (x + a) * (x + b) * (x + c)) :
    let W : WeierstrassCurve.Affine F := ⟨0, a + b + c, 0, a * b + a * c + b * c, a * b * c⟩
    ∃ (hP : W.Nonsingular x y) (x₂ y₂ : F) (h₂P : W.Nonsingular x₂ y₂),
      let P : W.Point := .some x y hP
      P + P = .some x₂ y₂ h₂P ∧
      x₂ + a = (((x + a) ^ 2 - (b - a) * (c - a)) / (2 * y)) ^ 2 ∧
      x₂ + b = (((x + b) ^ 2 - (a - b) * (c - b)) / (2 * y)) ^ 2 ∧
      x₂ + c = (((x + c) ^ 2 - (a - c) * (b - c)) / (2 * y)) ^ 2 := by sorry
