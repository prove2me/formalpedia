-- Prove2me | Theorems.hex_68.hex_ba.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm1_wedge_lagrange_coord
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:50.604792+00:00
-- url     : https://prove2.me/theorems/68bad5ad-1a4b-57e3-be3c-71f0ab499c9d
-- title:
--   Thm1 wedge lagrange coord: **Theorem 1(d) (General Wedge-Commutator Identity with Leakage):**
-- statement:
--   **Theorem 1(d) (General Wedge-Commutator Identity with Leakage):**
--   Exact coordinatewise vector Lagrange identity connecting `(‖a‖² - ‖c‖²) b`
--   to `⟨a + c, b⟩ (a - c)` and the wedge contraction `(a - c) ∧ b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L173-L197

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord {d : Nat} (a b c : Fin d → Int) (s : Fin d) :
    (normSqFin a - normSqFin c) * b s - dotFin (fun r => a r + c r) b * (a s - c s) =
    dotFin (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s)) := by sorry
