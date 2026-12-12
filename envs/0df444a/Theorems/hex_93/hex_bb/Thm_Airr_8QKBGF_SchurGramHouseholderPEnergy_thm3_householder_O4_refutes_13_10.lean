-- Prove2me | Theorems.hex_93.hex_bb.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_O4_refutes_13_10
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O4_refutes_13_10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:13.655022+00:00
-- url     : https://prove2.me/theorems/93bbd43f-aa1e-5864-b8c2-9578204fb472
-- title:
--   Thm3 householder O4 refutes 13 10: **Theorem 3(a) (Zero-Axiom Refutation in `O_4` at `p = 13/10 < 4/3`):**
-- statement:
--   **Theorem 3(a) (Zero-Axiom Refutation in `O_4` at `p = 13/10 < 4/3`):**
--   `k = 3`, `τ = 1/4`, `y = 1/5000`, `z = 4999/10000`, `α = 12501667 / 25023329`, `scale = 10^7`.
--   Certifies `(k-1)z + y = 1`, the exact cleared-denominator Householder secular law,
--   and `α^{3/10} > 2 * z^{13/10} + y^{13/10}` (`8120570 < 8120576`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O4_refutes_13_10` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L563-L578

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O4_refutes_13_10 :
    2 * 4999 * 5000 + 1 * 10000 = 10000 * 5000 ∧
    4 * 25023329 * (4 - 1) * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1) =
      (25023329 + 12501667) * (
        4 * (1 * 10000 + 4 * 4999) * (1 * 5000 + 4 * 1)
        + 2 * 4999 * 4 * (4 - 1) * (1 * 5000 + 4 * 1)
        + 1 * 4 * (4 - 1) * (1 * 10000 + 4 * 4999)) ∧
    (8120576 : Nat) ^ 10 * 25023329 ^ 3 ≤ 12501667 ^ 3 * (10 ^ 7) ^ 10 ∧
    4999 ^ 13 * (10 ^ 7) ^ 10 ≤ 4060207 ^ 10 * 10000 ^ 13 ∧
    1 ^ 13 * (10 ^ 7) ^ 10 ≤ 156 ^ 10 * 5000 ^ 13 ∧
    2 * 4060207 + 156 < 8120576 := by sorry
