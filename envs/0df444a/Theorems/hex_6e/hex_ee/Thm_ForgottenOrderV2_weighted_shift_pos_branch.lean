-- Prove2me | Theorems.hex_6e.hex_ee.Thm_ForgottenOrderV2_weighted_shift_pos_branch
-- name    : ForgottenOrderV2.weighted_shift_pos_branch
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:53.681242+00:00
-- url     : https://prove2.me/theorems/6eee3daa-b19b-5d51-be78-e3b84b60c2e0
-- title:
--   Weighted shift pos branch: Weighted-shift attainment branch 2 (`l2 >= 0`):
-- statement:
--   Weighted-shift attainment branch 2 (`l2 >= 0`):
--   For `C = a |2><1| + b |1><3|` with `a^2 = 2 l2` and `b^2 = -2 l3`,
--   the diagonal entries of `C C^* - C^* C` are `(b^2 - a^2, a^2, -b^2) = (2 l1, 2 l2, 2 l3)`,
--   and `||C||_2^2 = a^2 + b^2 = 2 (l2 - l3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.weighted_shift_pos_branch` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L120-L129

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.weighted_shift_pos_branch (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l2) (hb : b2 = -2 * l3) :
    (b2 - a2) = 2 * l1 ∧ a2 = 2 * l2 ∧ (-b2) = 2 * l3 ∧ a2 + b2 = 2 * (l2 - l3) := by sorry
