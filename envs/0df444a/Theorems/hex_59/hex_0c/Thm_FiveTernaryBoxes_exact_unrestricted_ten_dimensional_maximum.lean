-- Prove2me | Theorems.hex_59.hex_0c.Thm_FiveTernaryBoxes_exact_unrestricted_ten_dimensional_maximum
-- name    : FiveTernaryBoxes.exact_unrestricted_ten_dimensional_maximum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:16:25.492643+00:00
-- url     : https://prove2.me/theorems/590c2496-c17a-53f3-b2f8-143a9b0612e6
-- title:
--   Maximum coverage by five ternary boxes in dimension ten
-- statement:
--   In a ten-dimensional ternary cube, fix five words. A word is covered if it differs from at least one fixed word in every coordinate. Over all choices of the five words, the greatest possible number covered is 5080. The column patterns are unrestricted, including 3-1-1 and nonsurjective columns.
-- source:
--   Self-contained incidence/Bonferroni proof. Reuses the public balanced-box counting setup (https://prove2.me/theorems/f873b69a-8ac0-587f-9aa4-1fe430d70fcd); the unrestricted upper bound is proved separately.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
open scoped BigOperators

theorem FiveTernaryBoxes.exact_unrestricted_ten_dimensional_maximum : IsGreatest {n : ℕ | ∃ c : Fin 10 → Fin 5 → Fin 3,
    (Finset.univ.filter (fun x : Fin 10 → Fin 3 => ∃ v : Fin 5, ∀ j, x j ≠ c j v)).card = n} 5080 := by sorry
