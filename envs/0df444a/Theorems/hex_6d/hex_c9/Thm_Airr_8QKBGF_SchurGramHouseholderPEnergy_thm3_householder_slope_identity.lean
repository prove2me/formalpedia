-- Prove2me | Theorems.hex_6d.hex_c9.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_slope_identity
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_slope_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:04.175026+00:00
-- url     : https://prove2.me/theorems/6dc9506d-0f95-5c9c-b602-ad3e43616f5b
-- title:
--   Thm3 householder slope identity: **Theorem 3(g) (Exact Linear Slope Identity for `p_c^O(k+1) ≥ 2 - 2/k`):**
-- statement:
--   **Theorem 3(g) (Exact Linear Slope Identity for `p_c^O(k+1) ≥ 2 - 2/k`):**
--   The linear violation coefficient `p (k - 2) - 2 (k - 1)(p - 1)` equals `(2k - 2) - k p` identically,
--   strictly positive iff `p < 2 - 2/k`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_slope_identity` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L661-L669

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_slope_identity (k p : Int) :
    p * (k - 2) - 2 * (k - 1) * (p - 1) = (2 * k - 2) - k * p := by sorry
