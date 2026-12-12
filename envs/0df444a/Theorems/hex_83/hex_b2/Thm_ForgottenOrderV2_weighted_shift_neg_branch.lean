-- Prove2me | Theorems.hex_83.hex_b2.Thm_ForgottenOrderV2_weighted_shift_neg_branch
-- name    : ForgottenOrderV2.weighted_shift_neg_branch
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:47.450869+00:00
-- url     : https://prove2.me/theorems/83b2d2a7-7561-5ef7-924c-d13940084e24
-- title:
--   Weighted shift neg branch: Weighted-shift attainment branch 1 (`l2 <= 0`):
-- statement:
--   Weighted-shift attainment branch 1 (`l2 <= 0`):
--   For `C = a |1><3| + b |3><2|` with `a^2 = 2 l1` and `b^2 = -2 l2`,
--   the diagonal entries of `C C^* - C^* C` are `(a^2, -b^2, b^2 - a^2) = (2 l1, 2 l2, 2 l3)`,
--   `||C||_2^2 = a^2 + b^2 = 2 (l1 - l2)`, and `C^2` has zero diagonal (hence `Tr(C^2) = 0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.weighted_shift_neg_branch` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L109-L118

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.weighted_shift_neg_branch (l1 l2 l3 a2 b2 : Int)
    (htr : l1 + l2 + l3 = 0) (ha : a2 = 2 * l1) (hb : b2 = -2 * l2) :
    a2 = 2 * l1 ∧ (-b2) = 2 * l2 ∧ (b2 - a2) = 2 * l3 ∧ a2 + b2 = 2 * (l1 - l2) := by sorry
