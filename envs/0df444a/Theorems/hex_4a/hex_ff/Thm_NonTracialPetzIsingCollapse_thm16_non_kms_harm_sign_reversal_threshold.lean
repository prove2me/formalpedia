-- Prove2me | Theorems.hex_4a.hex_ff.Thm_NonTracialPetzIsingCollapse_thm16_non_kms_harm_sign_reversal_threshold
-- name    : NonTracialPetzIsingCollapse.thm16_non_kms_harm_sign_reversal_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:53:20.64215+00:00
-- url     : https://prove2.me/theorems/4affc9e6-8d85-5cc3-9307-3e6d15607fde
-- title:
--   Thm16 non kms harm sign reversal threshold: Theorem 16: Non-KMS Uncoupled W_2 Curvature Sign-Reversal Threshold (HARM & General f''(1) != -1/4):
-- statement:
--   Theorem 16: Non-KMS Uncoupled W_2 Curvature Sign-Reversal Threshold (HARM & General f''(1) != -1/4):
--       In n=2 uncoupled qubits (H = h1 Z1 + h2 Z2, alpha = (h1/h2 + h2/h1)/2), the HARM W_2 block
--       has eigenvalue 2 - (1/4)*sqrt(alpha^2 + 1), which turns strictly negative iff alpha^2 > 63
--       (cleared: (alpha^2 + 1) > 64 <=> alpha^2 > 63; e.g. at r = 20, alpha = 401/40 gives 401^2 + 40^2 > 64*40^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm16_non_kms_harm_sign_reversal_threshold` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L180-L189

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm16_non_kms_harm_sign_reversal_threshold (a d : Int) (hd : d > 0) (ha : a ≥ 8 * d) :
    a * a + d * d > 64 * d * d := by sorry
