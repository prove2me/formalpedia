-- Prove2me | Theorems.hex_75.hex_35.Thm_YMKStringTensions_graded_remainder_four_power_margin
-- name    : YMKStringTensions.graded_remainder_four_power_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:04:15.084197+00:00
-- url     : https://prove2.me/theorems/75356ef9-0b1f-503d-bd72-a35632ad5ac1
-- title:
--   Graded remainder four power margin: Remainder exponent dominance for every q0 >= 1: |k - q0| + 5 * q0 >= k + 4
-- statement:
--   Remainder exponent dominance for every q0 >= 1: |k - q0| + 5 * q0 >= k + 4.
--       (Formulated constructively on Nat via triangle inequality k <= diff + q0.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMKStringTensions.graded_remainder_four_power_margin` from `src/lean/KStringTensionCerts.lean` (`ARR-2026-2EV2GBS5C88TBS0C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact k-String Tension Enclosures, Z_N-Graded Homological Weight Floors, Antisymmetric-Symmetric Binding Dichotomy, and Constructive Strong-Coupling Exclusion o", AIRR.SCIENCE record ARR-2026-2EV2GBS5C88TBS0C, https://airr.science/papers/ARR-2026-2EV2GBS5C88TBS0C/ (DOI: 10.5281/zenodo.24648765) — src/lean/KStringTensionCerts.lean#L45-L59

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem YMKStringTensions.graded_remainder_four_power_margin (k q0 diff : Nat)
    (hq : 1 <= q0) (htri : k <= diff + q0) :
    k + 4 <= diff + 5 * q0 := by sorry
