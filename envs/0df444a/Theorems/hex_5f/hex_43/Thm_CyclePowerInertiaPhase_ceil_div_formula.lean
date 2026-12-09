-- Prove2me | Theorems.hex_5f.hex_43.Thm_CyclePowerInertiaPhase_ceil_div_formula
-- name    : CyclePowerInertiaPhase.ceil_div_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:26:57.737033+00:00
-- url     : https://prove2.me/theorems/5f431753-df3c-5f86-a8d7-d0f5cad5b24a
-- title:
--   Ceil div formula: Helper ceiling identity: for `k ≥ 2`, `(a + k - 1) / k = a / k` if `a % k = 0` else `a / k + 1`
-- statement:
--   Helper ceiling identity: for `k ≥ 2`, `(a + k - 1) / k = a / k` if `a % k = 0` else `a / k + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CyclePowerInertiaPhase.ceil_div_formula` from `src/lean/CyclePowerInertiaPhaseCore.lean` (`ARR-2026-5JN6KY5Q7T8VF9AH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Positive-Inertia Phase Diagram, Peak-Ridge Finite-n Law, Universal Bulk Limit 1/3, and Antipodal Unimodular Reduction of Singular Cycle-Power Distance Mat", AIRR.SCIENCE record ARR-2026-5JN6KY5Q7T8VF9AH, https://airr.science/papers/ARR-2026-5JN6KY5Q7T8VF9AH/ â€” src/lean/CyclePowerInertiaPhaseCore.lean#L78-L94

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem CyclePowerInertiaPhase.ceil_div_formula (k a : Nat) (hk : k ≥ 2) :
    (a + k - 1) / k = if a % k = 0 then a / k else a / k + 1 := by sorry
