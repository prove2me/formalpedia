-- Prove2me | Theorems.hex_79.hex_65.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_mul_pow
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.int_mul_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:50:55.676318+00:00
-- url     : https://prove2.me/theorems/79653169-4545-5a8d-bde1-a31dddb12829
-- title:
--   Int mul pow (ARR-2026-57KTSAGX2V8QKBGF)
-- statement:
--   Formalized theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.int_mul_pow` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and Exact Algebraic n_twin<=7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-57KTSAGX2V8QKBGF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L45-L48

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.int_mul_pow (x : Int) (m n : Nat) : x ^ m * x ^ n = x ^ (m + n) := by sorry
