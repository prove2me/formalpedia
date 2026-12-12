-- Prove2me | Theorems.hex_9c.hex_c5.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_zero_left
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_zero_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:51:49.884032+00:00
-- url     : https://prove2.me/theorems/9cc59b3e-fba9-54af-b3fa-3ee171286f9d
-- title:
--   Dot Fin zero left (ARR-2026-57KTSAGX2V8QKBGF)
-- statement:
--   Formalized theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_zero_left` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and Exact Algebraic n_twin<=7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-57KTSAGX2V8QKBGF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L110-L115

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_zero_left : {d : Nat} → (b : Fin d → Int) →
    dotFin (fun _ => 0) b = 0 := by sorry
