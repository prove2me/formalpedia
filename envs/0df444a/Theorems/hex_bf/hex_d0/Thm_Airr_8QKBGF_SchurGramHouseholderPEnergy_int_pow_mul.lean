-- Prove2me | Theorems.hex_bf.hex_d0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_pow_mul
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:51:06.8761+00:00
-- url     : https://prove2.me/theorems/bfd01f29-840b-5838-8f89-94e7ef2aa428
-- title:
--   Int pow mul (ARR-2026-57KTSAGX2V8QKBGF)
-- statement:
--   Formalized theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mul` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and Exact Algebraic n_twin<=7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-57KTSAGX2V8QKBGF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L50-L55

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.int_pow_mul (x y : Int) (k : Nat) : (x * y) ^ k = x ^ k * y ^ k := by sorry
