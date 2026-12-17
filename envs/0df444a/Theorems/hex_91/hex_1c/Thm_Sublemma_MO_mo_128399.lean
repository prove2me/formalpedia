-- Prove2me | Theorems.hex_91.hex_1c.Thm_Sublemma_MO_mo_128399
-- name    : Sublemma.MO.mo_128399
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:34:48.658915+00:00
-- url     : https://prove2.me/theorems/911c68f8-8346-5e5f-990c-74c1ef90f9d7
-- title:
--   Global maximum of non-concave function
-- statement:
--   # Global maximum of non-concave function
--
--   Source: https://mathoverflow.net/questions/128399
--   Credit: @faddat
--
--   The question gives three explicit functions
--
--     f_1(x_1..x_6) = x_1/(1+x_1-x_6) + x_2/(1+x_2-x_5) + x_3/(1+x_3-x_4)
--                   + x_4/(1+x_4-x_3) + x_5/(1+x_5-x_2) + x_6/(1+x_6-x_1),
--
--     f_2(x_1..x_10) = (x_1+x_2+x_3)/(1+x_1+x_2+x_3-x_10) + (x_1+x_4+x_5)/(1+x_1+x_4+x_5-x_9)
--                    + (x_2+x_4+x_6)/(1+x_2+x_4+x_6-x_8) + (x_3+x_5+x_6)/(1+x_3+x_5+x_6-x_7)
--                    + (x_1+x_7+x_8)/(1+x_1+x_7+x_8-x_6) + (x_2+x_7+x_9)/(1+x_2+x_7+x_9-x_5)
--                    + (x_3+x_8+x_9)/(1+x_3+x_8+x_9-x_4) + (x_4+x_7+x_10)/(1+x_4+x_7+x_10-x_3)
--                    + (x_5+x_8+x_10)/(1+x_5+x_8+x_10-x_2) + (x_6+x_9+x_10)/(1+x_6+x_9+x_10-x_1),
--
--     f_3(x_1..x_10) = x_1/(1+x_1-(x_8+x_9+x_10)) + x_2/(1+x_2-(x_6+x_7+x_10))
--                    + x_3/(1+x_3-(x_5+x_7+x_9)) + x_4/(1+x_4-(x_5+x_6+x_8))
--                    + x_5/(1+x_5-(x_3+x_4+x_10)) + x_6/(1+x_6-(x_2+x_4+x_9))
--                    + x_7/(1+x_7-(x_2+x_3+x_8)) + x_8/(1+x_8-(x_1+x_4+x_7))
--                    + x_9/(1+x_9-(x_1+x_3+x_6)) + x_10/(1+x_10-(x_1+x_2+x_5)),
--
--   `with sum_i x_i = 1 and x_i >= 0. I want to show that the global maximum for every f_i is
--   at forall (i,j): x_i = x_j. [edit] Each function has several maxima; I want to prove that
--   there is no bigger maximum than that of x_i = x_j.`
--
--   Formalisation. Variables are 0-indexed (`x 0` is x_1, ..., `x 9` is x_10), and the three
--   functions are transcribed term by term. The claim is stated for each of the three functions:
--   on the simplex (all `x i >= 0`, coordinates summing to 1) the value is at most the value at
--   the equal distribution (`fun _ => 1/6`, respectively `fun _ => 1/10`). The simplex constraint
--   is written out as an explicit sum.
--
--   Division by zero: on the simplex every denominator is nonnegative, and a denominator vanishes
--   only at boundary points where the corresponding numerator vanishes as well (a `0/0` term, for
--   instance x_6 = 1 in the first term of f_1). Lean evaluates such a term as 0, so the statement
--   below covers every point where the functions are defined (and assigns the harmless value 0 to
--   the undefined `0/0` terms at the remaining boundary points).
-- source:
--   https://mathoverflow.net/questions/128399

import Mathlib
import Definitions.hex_aa.hex_33.Def_Sublemma_Rem_mo_128399

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_128399 :
    (∀ x : Fin 6 → ℝ, (∀ i, 0 ≤ x i) → x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 1 →
        f1 x ≤ f1 (fun _ => 1 / 6)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f2 x ≤ f2 (fun _ => 1 / 10)) ∧
    (∀ x : Fin 10 → ℝ, (∀ i, 0 ≤ x i) →
        x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 = 1 →
        f3 x ≤ f3 (fun _ => 1 / 10)) := by sorry
end Sublemma.MO
