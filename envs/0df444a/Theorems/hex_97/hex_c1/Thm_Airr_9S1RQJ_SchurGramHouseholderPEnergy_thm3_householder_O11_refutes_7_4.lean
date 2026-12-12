-- Prove2me | Theorems.hex_97.hex_c1.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm3_householder_O11_refutes_7_4
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:53.593639+00:00
-- url     : https://prove2.me/theorems/97c15bec-0a71-5bd8-9f5d-f69a89200ffc
-- title:
--   Thm3 householder O11 refutes 7 4: **Theorem 3(e) (Zero-Axiom Refutation in `O_{11}` at `p = 7/4 = 1.75`):**
-- statement:
--   **Theorem 3(e) (Zero-Axiom Refutation in `O_{11}` at `p = 7/4 = 1.75`):**
--   `k = 10`, `τ = 4/9`, `y = 1/2000`, `z = 1999/18000`, `α = 17778039 / 160181941`, `scale = 10^7`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{3/4} > 9 * z^{7/4} + y^{7/4}` (`1922840 < 1922882`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L629-L643

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O11_refutes_7_4 :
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
