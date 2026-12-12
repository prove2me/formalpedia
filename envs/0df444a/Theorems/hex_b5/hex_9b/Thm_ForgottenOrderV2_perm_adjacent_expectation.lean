-- Prove2me | Theorems.hex_b5.hex_9b.Thm_ForgottenOrderV2_perm_adjacent_expectation
-- name    : ForgottenOrderV2.perm_adjacent_expectation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:52.493055+00:00
-- url     : https://prove2.me/theorems/b59b31d3-8e47-5068-a8dd-e75f5a8faf49
-- title:
--   Perm adjacent expectation (ARR-2026-1PT4297HNX9T4RBD)
-- statement:
--   Formalized theorem `ForgottenOrderV2.perm_adjacent_expectation` from **Sharp Costs and Exact Semigroups from Forgotten Quantum Order** (`ARR-2026-1PT4297HNX9T4RBD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L363-L367

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.perm_adjacent_expectation :
    allPerms3.length = 6 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 0 2 p)).sum = 2 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 1 2 p)).sum = -2 := by sorry
