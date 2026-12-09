-- Prove2me | Theorems.hex_a4.hex_a6.Thm_CyclePowerInertiaPhase_thm3_closed_form_identities_and_gaps
-- name    : CyclePowerInertiaPhase.thm3_closed_form_identities_and_gaps
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:27:10.200537+00:00
-- url     : https://prove2.me/theorems/a4a64ca9-2b7f-5348-952b-a430cb6db2e8
-- title:
--   Thm3 closed form identities and gaps: Universal cleared-integer identities for `s = 1`, `s = 3`, `s = k` (odd), and `s = 0, 2`,
-- statement:
--   Universal cleared-integer identities for `s = 1`, `s = 3`, `s = k` (odd), and `s = 0, 2`,
--   including the universal strict `< 5/12` gap bound on all non-peak closed-form families.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CyclePowerInertiaPhase.thm3_closed_form_identities_and_gaps` from `src/lean/CyclePowerInertiaPhaseCore.lean` (`ARR-2026-5JN6KY5Q7T8VF9AH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Positive-Inertia Phase Diagram, Peak-Ridge Finite-n Law, Universal Bulk Limit 1/3, and Antipodal Unimodular Reduction of Singular Cycle-Power Distance Mat", AIRR.SCIENCE record ARR-2026-5JN6KY5Q7T8VF9AH, https://airr.science/papers/ARR-2026-5JN6KY5Q7T8VF9AH/ â€” src/lean/CyclePowerInertiaPhaseCore.lean#L187-L289

import Definitions.hex_a3.hex_28.Def_CyclePowerInertiaPhaseCore_8VF9AH

open CyclePowerInertiaPhase

theorem CyclePowerInertiaPhase.thm3_closed_form_identities_and_gaps (k : Nat) (hk : k ≥ 3) :
    let M := (k - 1) / 2
    let N := k / 2
    -- s = 1 exact collapse across BOTH parities: M(M+1) + N(2k - N - 1) = k(k - 1)
    (M * (M + 1) + N * (2 * k - N - 1) = k * (k - 1)) ∧
    -- s = 3 strict < 5/12 gap (3 | k and 3 ∤ k)
    (2 * (5 * k - 9) < 5 * (2 * k - 3)) ∧
    (2 * (5 * k * k - 9 * k + 4) < 5 * k * (2 * k - 3)) ∧
    -- s = k (odd k >= 3) strict < 5/12 gap: 12 * (k - 1)^2 < 20 * k * (k - 2)
    (12 * (k - 1) * (k - 1) < 20 * k * (k - 2)) ∧
    -- s = 0, 2 strict < 1/8 bound: 8 * M * (k - 1 - M) < 2 * k * (k - 1)
    (4 * M * (k - 1 - M) < k * (k - 1)) := by sorry
