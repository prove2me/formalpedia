-- Prove2me | Theorems.hex_61.hex_ff.Thm_GelfandFomin_example1
-- name    : GelfandFomin.example1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:07:25.121509+00:00
-- url     : https://prove2.me/theorems/61ff8aa3-f82e-5d6d-b20b-a342058a342b
-- title:
--   Example 1: the circle (y-2)^2 + x^2 = 5
-- statement:
--   $y=2-\sqrt{5-x^2}$ has $y(1)=0$, $y(2)=1$, and on $[1,2]$ lies on $(y-2)^2+x^2=5$, has $y'=x/\sqrt{5-x^2}$, and $y'/(x\sqrt{1+y'^2})=1/\sqrt5$.
-- source:
--   I. M. Gelfand and S. V. Fomin, Calculus of Variations (Prentice-Hall 1963; Dover 2000), Ch. 1, Sec. 4.2, Example 1, pp. 19-20

import Mathlib

namespace GelfandFomin
open Set
theorem example1 :
    (2 - Real.sqrt (5 - 1 ^ 2) = 0 ∧ 2 - Real.sqrt (5 - 2 ^ 2) = 1) ∧
    ∀ x ∈ Set.Icc (1 : ℝ) 2,
      ((2 - Real.sqrt (5 - x ^ 2)) - 2) ^ 2 + x ^ 2 = 5 ∧
      HasDerivAt (fun t => 2 - Real.sqrt (5 - t ^ 2)) (x / Real.sqrt (5 - x ^ 2)) x ∧
      x / Real.sqrt (5 - x ^ 2) / (x * Real.sqrt (1 + (x / Real.sqrt (5 - x ^ 2)) ^ 2)) =
        1 / Real.sqrt 5 := by sorry
end GelfandFomin
