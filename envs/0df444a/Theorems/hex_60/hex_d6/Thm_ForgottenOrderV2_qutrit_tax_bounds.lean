-- Prove2me | Theorems.hex_60.hex_d6.Thm_ForgottenOrderV2_qutrit_tax_bounds
-- name    : ForgottenOrderV2.qutrit_tax_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:26.69305+00:00
-- url     : https://prove2.me/theorems/60d6fed0-a43a-50eb-811f-04099e72beca
-- title:
--   Qutrit tax bounds: Exact qutrit middle-eigenvalue tax range (Eq. 15, cleared of denominators):
-- statement:
--   Exact qutrit middle-eigenvalue tax range (Eq. 15, cleared of denominators):
--   For traceless `l1 >= l2 >= l3` with `l1 + l2 + l3 = 0` and `||F||_1 = |l1| + |l2| + |l3|`,
--   we have `||F||_1 <= ||F||_1 + 2|l2| <= (3/2) ||F||_1`, i.e.,
--   `2 * (||F||_1 + 2|l2|) <= 3 * ||F||_1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.qutrit_tax_bounds` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L73-L86

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.qutrit_tax_bounds (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (iabs l1 + iabs l2 + iabs l3) ≤ (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 ∧
    2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) ≤ 3 * (iabs l1 + iabs l2 + iabs l3) := by sorry
