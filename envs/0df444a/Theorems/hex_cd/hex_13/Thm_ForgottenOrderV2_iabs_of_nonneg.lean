-- Prove2me | Theorems.hex_cd.hex_13.Thm_ForgottenOrderV2_iabs_of_nonneg
-- name    : ForgottenOrderV2.iabs_of_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:27:41.981386+00:00
-- url     : https://prove2.me/theorems/cd138c47-9817-5724-bd86-25ad8a015222
-- title:
--   Iabs of nonneg (ARR-2026-1PT4297HNX9T4RBD)
-- statement:
--   Formalized theorem `ForgottenOrderV2.iabs_of_nonneg` from **Sharp Costs and Exact Semigroups from Forgotten Quantum Order** (`ARR-2026-1PT4297HNX9T4RBD`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L36-L38

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.iabs_of_nonneg {x : Int} (h : 0 ≤ x) : iabs x = x := by sorry
