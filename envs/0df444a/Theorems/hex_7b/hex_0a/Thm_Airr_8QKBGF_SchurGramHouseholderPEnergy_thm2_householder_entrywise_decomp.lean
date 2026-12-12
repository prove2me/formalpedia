-- Prove2me | Theorems.hex_7b.hex_0a.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm2_householder_entrywise_decomp
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:51:55.43628+00:00
-- url     : https://prove2.me/theorems/7b0adc93-0bd2-5351-bb5c-f10c147db737
-- title:
--   Thm2 householder entrywise decomp: **Theorem 2(a) (Householder Entrywise-Square Decomposition):**
-- statement:
--   **Theorem 2(a) (Householder Entrywise-Square Decomposition):**
--   `(1 - 2p)^2 = (1 - 4p) + 4p^2`, establishing `(I - 2ww^T)^{∘2} = diag(1 - 4p) + 4pp^T`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L201-L210

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp (p : Int) :
    (1 - 2 * p) * (1 - 2 * p) = (1 - 4 * p) + 4 * p * p := by sorry
