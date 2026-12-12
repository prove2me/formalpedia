-- Prove2me | Theorems.hex_d6.hex_05.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_O7_refutes_8_5
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:41.640852+00:00
-- url     : https://prove2.me/theorems/d6050446-36ad-592a-bf1e-66e36c8ab35d
-- title:
--   Thm3 householder O7 refutes 8 5: **Theorem 3(d) (Zero-Axiom Refutation in `O_7` at `p = 8/5 = 1.60 > 3/2`):**
-- statement:
--   **Theorem 3(d) (Zero-Axiom Refutation in `O_7` at `p = 8/5 = 1.60 > 3/2`):**
--   `k = 6`, `τ = 2/5`, `y = 1/1000`, `z = 999/5000`, `α = 2400211 / 12030977`, `scale = 10^6`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{3/5} > 5 * z^{8/5} + y^{8/5}` (`380141 < 380162`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L613-L627

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5 :
    5 * 999 * 1000 + 1 * 5000 = 5000 * 1000 ∧
    4 * 12030977 * (5 - 2) * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1) =
      (12030977 + 2400211) * (
        5 * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1)
        + 5 * 999 * 5 * (5 - 2) * (2 * 1000 + 5 * 1)
        + 1 * 5 * (5 - 2) * (2 * 5000 + 5 * 999)) ∧
    (380162 : Nat) ^ 5 * 12030977 ^ 3 ≤ 2400211 ^ 3 * (10 ^ 6) ^ 5 ∧
    999 ^ 8 * (10 ^ 6) ^ 5 ≤ 76025 ^ 5 * 5000 ^ 8 ∧
    1 ^ 8 * (10 ^ 6) ^ 5 ≤ 16 ^ 5 * 1000 ^ 8 ∧
    5 * 76025 + 16 < 380162 := by sorry
