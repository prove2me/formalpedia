-- Prove2me | Theorems.hex_8b.hex_9d.Thm_Helfgott_numerics_goal_book_to_level
-- name    : Helfgott.numerics_goal_book_to_level
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T12:46:33.061366+00:00
-- url     : https://prove2.me/theorems/8b9d7286-d116-53cd-bfeb-c0e5abf844bc
-- title:
--   Book-level witness implies the bound at the explicit truncation level
-- statement:
--   ## From a book-level witness to the explicit truncation level
--
--   The book-level certificate supplies a witness `w` with `Mexprbook x w ≤ 1.007` and `2w ≤ (2√(x/784))^{0.6}`. Since `r2book x = ⌊(2√(x/784))^{0.6}/2⌋`, this gives `w ≤ r2book x`. On the admissible range the assembly functional is antitone in the truncation level: increasing the level by one changes `Mexprbook` by `(ĝ(x/49,n+1) − ĝ(x/49,n))(σ − L(n)σ/D) ≤ 0`, because `ĝ` decreases in its second argument and `L(n) ≤ D(x)`. Hence `Mexprbook x (r2book x) ≤ Mexprbook x w ≤ 1.007`.
-- source:
--   calr3/ternary-goldbach MinorArcs/MinorTotal.lean, NumericsGoal; the monotonicity of Mexpr in the truncation level.

import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_c0.hex_06.Def_Helfgott_MinorTotalLevel
import Definitions.hex_a1.hex_c5.Def_Helfgott_NumericsGoalBook
import Mathlib

namespace Helfgott

theorem numerics_goal_book_to_level (x : ℝ) (hx : (49 : ℝ)*10^25 ≤ x)
    (hg : NumericsGoalBook x) :
    Mexprbook x (r2book x) ≤ (1007 / 1000 : ℝ) := by sorry

end Helfgott
