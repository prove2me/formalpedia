-- Prove2me | Theorems.hex_88.hex_46.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_quadratic_holder_ball_14_5
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_quadratic_holder_ball_14_5
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:43.067006+00:00
-- url     : https://prove2.me/theorems/8846b042-9341-5ad0-a802-c07a08dcccdf
-- title:
--   Quadratic Hölder ball at p = 14/5
-- statement:
--   Let p = 14/5. Take any nonnegative probability vector w at Euclidean distance at most 11/2000 from the uniform four-vector. With q = p/(p−1), r = 2/(2−q) and α = (∑ wᵢʳ)^(1−q/2), the three equal coefficients α are nonnegative and have total at most the cyclic cap at w₀. For every x, the weighted q-power sum of the four Walsh coordinates divided by two is at most α ∑ |xⱼ|^q, with shift zero.
-- source:
--   https://github.com/m66se/mathematical/issues/2256

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_quadratic_holder_ball_14_5
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hball : ∑ i, (w i - 1/4)^2 ≤ (11/2000 : ℝ)^2) :
    let p : ℝ := 14/5
    let q := p/(p-1)
    let r := 2/(2-q)
    let α := (∑ i, (w i)^r)^(1-q/2)
    0 ≤ α ∧
    3 * α ≤ w 0 * (1 / cyclicConstant p)^q + (1-w 0) * (2 - 1 / cyclicConstant p)^q ∧
    ∀ x : Fin 3 → ℝ,
      let c := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2, -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
      (∑ i, w i * |c i / 2|^q) ≤ ∑ j, α * |x j|^q := by sorry
