-- Prove2me | Theorems.hex_8e.hex_bd.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm4_n7_exact_root_brackets
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:34.254501+00:00
-- url     : https://prove2.me/theorems/8ebd7680-29af-5eb8-8679-0faa0c2079fe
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
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L729-L744

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_n7_exact_root_brackets :
    (4 * 104378 ^ 3 + 7 * 104378 ^ 2 * 100000 : Nat) < 4 * 104378 * 100000 ^ 2 + 8 * 100000 ^ 3 ∧
    4 * 104379 * 100000 ^ 2 + 8 * 100000 ^ 3 < 4 * 104379 ^ 3 + 7 * 104379 ^ 2 * 100000 ∧
    306417 ^ 3 + 8 * 100000 ^ 3 < 12 * 306417 * 100000 ^ 2 ∧
    12 * 306418 * 100000 ^ 2 < 306418 ^ 3 + 8 * 100000 ^ 3 ∧
    223606 ^ 2 < 5 * 100000 ^ 2 ∧
    5 * 100000 ^ 2 < 223607 ^ 2 ∧
    8 * 90096 ^ 3 + 100000 ^ 3 < 4 * 90096 ^ 2 * 100000 + 4 * 90096 * 100000 ^ 2 ∧
    4 * 90097 ^ 2 * 100000 + 4 * 90097 * 100000 ^ 2 < 8 * 90097 ^ 3 + 100000 ^ 3 := by sorry
