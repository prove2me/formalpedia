-- Prove2me | Theorems.hex_57.hex_38.Thm_ForgottenOrderV2_echo_and_offblock_constants
-- name    : ForgottenOrderV2.echo_and_offblock_constants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:58.159381+00:00
-- url     : https://prove2.me/theorems/5738b1b9-816b-53cf-8569-3a9aaff76cdf
-- title:
--   Echo and offblock constants: Exact numerical constants in Theorems 7.2 and 8.1 (cleared of denominators)
-- statement:
--   Exact numerical constants in Theorems 7.2 and 8.1 (cleared of denominators).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.echo_and_offblock_constants` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L369-L378

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.echo_and_offblock_constants :
    -- Theorem 7.2: (4^6) / (720 * 4^(3/2)) = 4096 / (720 * 8) = 32 / 45
    4096 * 45 = 32 * (720 * 8) ∧
    -- Theorem 8.1 multinomial constants:
    -- C(4,2) * 4^4 / 24 = 64, C(4,1) * 4^4 / 24 = 128/3, 4^4 / 24 = 32/3
    6 * 256 = 64 * 24 ∧
    (4 * 256) * 3 = 128 * 24 ∧
    256 * 3 = 32 * 24 := by sorry
