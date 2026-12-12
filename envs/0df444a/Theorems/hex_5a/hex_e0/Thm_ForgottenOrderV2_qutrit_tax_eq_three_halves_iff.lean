-- Prove2me | Theorems.hex_5a.hex_e0.Thm_ForgottenOrderV2_qutrit_tax_eq_three_halves_iff
-- name    : ForgottenOrderV2.qutrit_tax_eq_three_halves_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:41.603068+00:00
-- url     : https://prove2.me/theorems/5ae08baa-8f02-5559-aeb0-4bbe3578e34a
-- title:
--   Qutrit tax eq three halves iff: Tax reaches the upper bound 3/2 iff `l1 = l2` or `l2 = l3`
-- statement:
--   Tax reaches the upper bound 3/2 iff `l1 = l2` or `l2 = l3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.qutrit_tax_eq_three_halves_iff` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L97-L107

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.qutrit_tax_eq_three_halves_iff (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    (2 * ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2) = 3 * (iabs l1 + iabs l2 + iabs l3)) ↔
      (l1 = l2 ∨ l2 = l3) := by sorry
