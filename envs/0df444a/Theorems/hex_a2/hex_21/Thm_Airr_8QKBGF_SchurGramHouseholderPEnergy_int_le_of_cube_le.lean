-- Prove2me | Theorems.hex_a2.hex_21.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_le_of_cube_le
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.int_le_of_cube_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:54:02.768014+00:00
-- url     : https://prove2.me/theorems/a22103b3-83e1-585d-961f-0e08f33fab27
-- title:
--   Int le of cube le (ARR-2026-57KTSAGX2V8QKBGF)
-- statement:
--   Formalized theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.int_le_of_cube_le` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and Exact Algebraic n_twin<=7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-57KTSAGX2V8QKBGF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L57-L70

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.int_le_of_cube_le {a b : Int} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by sorry
