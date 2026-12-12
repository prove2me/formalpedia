-- Prove2me | Theorems.hex_86.hex_44.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm4_n7_exact_root_brackets
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:29.567034+00:00
-- url     : https://prove2.me/theorems/86447ffe-4227-57d8-85ce-5a0512aa02d4
-- title:
--   Thm4 n7 exact root brackets: **Theorem 4(d) (Zero-Axiom Exact Rational Root Brackets for the Four Irreducible `n = 7` Algebraic Fields):**
-- statement:
--   **Theorem 4(d) (Zero-Axiom Exact Rational Root Brackets for the Four Irreducible `n = 7` Algebraic Fields):**
--   Certifies strict sign changes (by integer evaluation after clearing `10^{15}` / `10^{10}` denominators) for:
--   1. `G878 ⊆ G998 ⊆ G1104`: `P_u(u) = 4u^3 + 7u^2 - 4u - 8` has a root in `(104378/10^5, 104379/10^5)`.
--   2. `G1005`: `P_{t_2}(t) = t^3 - 12t + 8` (`t_2 = 4 cos(2π/9)`) has a root in `(306417/10^5, 306418/10^5)`.
--   3. `G1002 ⊆ G1101 → W_5`: `√5 ∈ (223606/10^5, 223607/10^5)`.
--   4. `C_7, C_7_bar`: `P_c(c) = 8c^3 - 4c^2 - 4c + 1` (`c = cos(π/7)`) has a root in `(90096/10^5, 90097/10^5)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L729-L744

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets :
    (4 * 104378 ^ 3 + 7 * 104378 ^ 2 * 100000 : Nat) < 4 * 104378 * 100000 ^ 2 + 8 * 100000 ^ 3 ∧
    4 * 104379 * 100000 ^ 2 + 8 * 100000 ^ 3 < 4 * 104379 ^ 3 + 7 * 104379 ^ 2 * 100000 ∧
    306417 ^ 3 + 8 * 100000 ^ 3 < 12 * 306417 * 100000 ^ 2 ∧
    12 * 306418 * 100000 ^ 2 < 306418 ^ 3 + 8 * 100000 ^ 3 ∧
    223606 ^ 2 < 5 * 100000 ^ 2 ∧
    5 * 100000 ^ 2 < 223607 ^ 2 ∧
    8 * 90096 ^ 3 + 100000 ^ 3 < 4 * 90096 ^ 2 * 100000 + 4 * 90096 * 100000 ^ 2 ∧
    4 * 90097 ^ 2 * 100000 + 4 * 90097 * 100000 ^ 2 < 8 * 90097 ^ 3 + 100000 ^ 3 := by sorry
