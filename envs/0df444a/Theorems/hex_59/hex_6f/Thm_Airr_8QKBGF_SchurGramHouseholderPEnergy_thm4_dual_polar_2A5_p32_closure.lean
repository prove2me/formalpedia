-- Prove2me | Theorems.hex_59.hex_6f.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm4_dual_polar_2A5_p32_closure
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:21.645363+00:00
-- url     : https://prove2.me/theorems/596f0134-f452-5c52-a982-74913b3054f7
-- title:
--   Thm4 dual polar 2 A5 p32 closure: **Theorem 4(b) (Zero-Axiom Exact Both-Direction `p = 3/2` Closure for `^2A_5(2)`):**
-- statement:
--   **Theorem 4(b) (Zero-Axiom Exact Both-Direction `p = 3/2` Closure for `^2A_5(2)`):**
--   1. Direction 1 (`E_{3/2}^+ ≤ √2 E_{3/2}^-`) reduces to `81 ≤ 22√6 + 5√42`,
--      certified via `53^2 < 22^2 * 6`, `32^2 < 5^2 * 42`, `81 < 53 + 32`.
--   2. Direction 2 (`E_{3/2}^- ≤ √2 E_{3/2}^+`) reduces to `44√3 + 9√21 ≤ 162√2`,
--      certified via `44^2 * 3 < 77^2`, `9^2 * 21 < 42^2`, `77 + 42 < 229`, `229^2 < 162^2 * 2`.
--   3. Spectral sanity checks: `tr(A) = 0`, `∑ m_j = 891`, `tr(A^2) = 891 * 42`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L686-L703

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure :
    53 ^ 2 < 22 ^ 2 * 6 ∧
    32 ^ 2 < 5 ^ 2 * 42 ∧
    81 < 53 + 32 ∧
    44 ^ 2 * 3 < 77 ^ 2 ∧
    9 ^ 2 * 21 < 42 ^ 2 ∧
    77 + 42 < 229 ∧
    229 ^ 2 < 162 ^ 2 * 2 ∧
    1 * 42 + 252 * 9 = 616 * 3 + 22 * 21 ∧
    1 + 252 + 616 + 22 = 891 ∧
    1 * 42 ^ 2 + 252 * 9 ^ 2 + 616 * 3 ^ 2 + 22 * 21 ^ 2 = 891 * 42 := by sorry
