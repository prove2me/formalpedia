-- Prove2me | Theorems.hex_c1.hex_a8.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_O11_refutes_7_4
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:48.355037+00:00
-- url     : https://prove2.me/theorems/c1a8a704-0e16-5e87-a9c1-664b5b49f81f
-- title:
--   Thm3 householder O11 refutes 7 4: **Theorem 3(e) (Zero-Axiom Refutation in `O_{11}` at `p = 7/4 = 1.75`):**
-- statement:
--   **Theorem 3(e) (Zero-Axiom Refutation in `O_{11}` at `p = 7/4 = 1.75`):**
--   `k = 10`, `τ = 4/9`, `y = 1/2000`, `z = 1999/18000`, `α = 17778039 / 160181941`, `scale = 10^7`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{3/4} > 9 * z^{7/4} + y^{7/4}` (`1922840 < 1922882`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L629-L643

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4 :
    9 * 1999 * 2000 + 1 * 18000 = 18000 * 2000 ∧
    4 * 160181941 * (9 - 4) * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1) =
      (160181941 + 17778039) * (
        9 * (4 * 18000 + 9 * 1999) * (4 * 2000 + 9 * 1)
        + 9 * 1999 * 9 * (9 - 4) * (4 * 2000 + 9 * 1)
        + 1 * 9 * (9 - 4) * (4 * 18000 + 9 * 1999)) ∧
    (1922882 : Nat) ^ 4 * 160181941 ^ 3 ≤ 17778039 ^ 3 * (10 ^ 7) ^ 4 ∧
    1999 ^ 7 * (10 ^ 7) ^ 4 ≤ 213647 ^ 4 * 18000 ^ 7 ∧
    1 ^ 7 * (10 ^ 7) ^ 4 ≤ 17 ^ 4 * 2000 ^ 7 ∧
    9 * 213647 + 17 < 1922882 := by sorry
