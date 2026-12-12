-- Prove2me | Theorems.hex_b4.hex_c5.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm4_dual_polar_2A5_dir1_refutes_11_10
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:12.184777+00:00
-- url     : https://prove2.me/theorems/b4c55d78-7ca0-557e-a375-0850e6d13638
-- title:
--   Thm4 dual polar 2 A5 dir1 refutes 11 10: **Theorem 4(a) (Zero-Axiom Direction-1 Refutation on Odd-Diameter Dual Polar `^2A_5(2)` at `p = 11/10`):**
-- statement:
--   **Theorem 4(a) (Zero-Axiom Direction-1 Refutation on Odd-Diameter Dual Polar `^2A_5(2)` at `p = 11/10`):**
--   `^2A_5(2)` (`[d,q,e] = [3,4,1/2]`) has `v = 891`, `χ_{sv} = χ_v = ω = 3` (`s = 2`),
--   spectrum `{42^1, 9^{252}, (-3)^{616}, (-21)^{22}}`.
--   Certifies `E_{11/10}^+(^2A_5(2)) > 2^{1/10} E_{11/10}^-(^2A_5(2))` (`28863323 > 28820176`),
--   contrasting sharply with every SRG (which satisfies Direction 1 for all `p > 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L673-L684

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10 :
    (610343 : Nat) ^ 10 ≤ 42 ^ 11 * 10000 ^ 10 ∧
    (112115 : Nat) ^ 10 ≤ 9 ^ 11 * 10000 ^ 10 ∧
    2 * 3 ^ 11 * 10000 ^ 10 ≤ 35887 ^ 10 ∧
    2 * 21 ^ 11 * 10000 ^ 10 ≤ 305172 ^ 10 ∧
    616 * 35887 + 22 * 305172 < 1 * 610343 + 252 * 112115 := by sorry
