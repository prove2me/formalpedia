-- Prove2me | Theorems.hex_d1.hex_38.Thm_CyclePowerInertiaPhase_thm2b_antipodal_sum_s0_universal
-- name    : CyclePowerInertiaPhase.thm2b_antipodal_sum_s0_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:27:41.898613+00:00
-- url     : https://prove2.me/theorems/d1383bec-d279-569f-83f3-3f93233b411a
-- title:
--   Thm2b antipodal sum s0 universal: Universal antipodal sum at `s = 0`: for every `k ≥ 1`, `q ≥ 1`, and `0 ≤ r ≤ k * q`,
-- statement:
--   Universal antipodal sum at `s = 0`: for every `k ≥ 1`, `q ≥ 1`, and `0 ≤ r ≤ k * q`,
--   `⌈r / k⌉ + ⌈(k*q - r) / k⌉` equals `q` if `k ∣ r` and `q + 1` otherwise!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CyclePowerInertiaPhase.thm2b_antipodal_sum_s0_universal` from `src/lean/CyclePowerInertiaPhaseCore.lean` (`ARR-2026-5JN6KY5Q7T8VF9AH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Positive-Inertia Phase Diagram, Peak-Ridge Finite-n Law, Universal Bulk Limit 1/3, and Antipodal Unimodular Reduction of Singular Cycle-Power Distance Mat", AIRR.SCIENCE record ARR-2026-5JN6KY5Q7T8VF9AH, https://airr.science/papers/ARR-2026-5JN6KY5Q7T8VF9AH/ â€” src/lean/CyclePowerInertiaPhaseCore.lean#L147-L183

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem CyclePowerInertiaPhase.thm2b_antipodal_sum_s0_universal (k q r : Nat) (hk : k ≥ 1) (hr : r ≤ k * q) :
    (r + k - 1) / k + (k * q - r + k - 1) / k = if r % k = 0 then q else q + 1 := by sorry
