-- Prove2me | Theorems.hex_88.hex_b0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_scale_left
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_scale_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:51:40.713423+00:00
-- url     : https://prove2.me/theorems/88b00499-a4c1-508d-9ab1-4e61e0132893
-- title:
--   Dot Fin scale left (ARR-2026-57KTSAGX2V8QKBGF)
-- statement:
--   Formalized theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_scale_left` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and Exact Algebraic n_twin<=7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-57KTSAGX2V8QKBGF`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L103-L108

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_scale_left : {d : Nat} → (s : Int) → (a b : Fin d → Int) →
    dotFin (fun i => s * a i) b = s * dotFin a b := by sorry
