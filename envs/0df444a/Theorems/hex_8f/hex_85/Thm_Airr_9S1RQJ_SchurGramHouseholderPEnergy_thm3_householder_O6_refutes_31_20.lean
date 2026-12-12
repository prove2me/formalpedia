-- Prove2me | Theorems.hex_8f.hex_85.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm3_householder_O6_refutes_31_20
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:41.878316+00:00
-- url     : https://prove2.me/theorems/8f85899c-a5ea-5844-b417-cbeec7e85859
-- title:
--   Thm3 householder O6 refutes 31 20: **Theorem 3(c) (Zero-Axiom Refutation in `O_6` at `p = 31/20 = 1.55 > 3/2`!!):**
-- statement:
--   **Theorem 3(c) (Zero-Axiom Refutation in `O_6` at `p = 31/20 = 1.55 > 3/2`!!):**
--   `k = 5`, `τ = 3/8`, `y = 1/1000`, `z = 999/4000`, `α = 1250171 / 5013989`, `scale = 10^6`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{11/20} > 4 * z^{31/20} + y^{31/20}` (`465819 < 465835`),
--   breaking `p = 3/2` inside `O_6 ⊂ S_6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L596-L611

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20 :
    4 * 999 * 1000 + 1 * 4000 = 4000 * 1000 ∧
    4 * 5013989 * (8 - 3) * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1) =
      (5013989 + 1250171) * (
        8 * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1)
        + 4 * 999 * 8 * (8 - 3) * (3 * 1000 + 8 * 1)
        + 1 * 8 * (8 - 3) * (3 * 4000 + 8 * 999)) ∧
    (465835 : Nat) ^ 20 * 5013989 ^ 11 ≤ 1250171 ^ 11 * (10 ^ 6) ^ 20 ∧
    999 ^ 31 * (10 ^ 6) ^ 20 ≤ 116449 ^ 20 * 4000 ^ 31 ∧
    1 ^ 31 * (10 ^ 6) ^ 20 ≤ 23 ^ 20 * 1000 ^ 31 ∧
    4 * 116449 + 23 < 465835 := by sorry
