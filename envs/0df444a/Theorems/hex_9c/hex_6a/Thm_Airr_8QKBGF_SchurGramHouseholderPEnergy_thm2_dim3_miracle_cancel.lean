-- Prove2me | Theorems.hex_9c.hex_6a.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm2_dim3_miracle_cancel
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:01.607112+00:00
-- url     : https://prove2.me/theorems/9c6a72dc-e822-5f4b-984b-1ac3338e8e1f
-- title:
--   Thm2 dim3 miracle cancel: **Theorem 2(b) (Dimension-3 Miracle Cancellation — Homogenized):**
-- statement:
--   **Theorem 2(b) (Dimension-3 Miracle Cancellation — Homogenized):**
--   Clearing denominators of `1/(1 - τ) + (τ + 2z)/(τ² + τ + z) - 2 = (2τ³ + z)/((1 - τ)(τ² + τ + z))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L212-L231

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel (tau z S : Int) :
    S * (tau * tau + S * tau + z) + (S - tau) * (S * tau + 2 * z)
      - 2 * (S - tau) * (tau * tau + S * tau + z) = 2 * tau * tau * tau + S * z := by sorry
