-- Prove2me | Theorems.hex_a1.hex_b4.Thm_NonTracialAsymmetricBsm_thm17_wf4_qvec_matrix_det_identity
-- name    : NonTracialAsymmetricBsm.thm17_wf4_qvec_matrix_det_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:15:16.191144+00:00
-- url     : https://prove2.me/theorems/a1b49593-51d3-50c4-b11f-c77ac423645c
-- title:
--   Thm17 wf4 qvec matrix det identity: Theorem 17 (Exact Matrix-Level Determinant Identity of Q_vec(al, be) from Entries):
-- statement:
--   Theorem 17 (Exact Matrix-Level Determinant Identity of Q_vec(al, be) from Entries):
--       Directly verifies that Mat2 constructed from the exact entries of 4*(al*be+1)*Q_vec(al, be)
--       satisfies det(4*(al*be+1)*Q_vec) = 4*(al*be+1)*wf4VecDetNum(al, be)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm17_wf4_qvec_matrix_det_identity` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L379-L389

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm17_wf4_qvec_matrix_det_identity (al be : Int) :
    let q11 := 12 * al ^ 2 * be ^ 2 + 16 * al ^ 2 * be + 23 * al * be + 16 * al + 7
    let q22 := 4 * (-(3 * al ^ 2 * be - 7 * al * be ^ 2 - 5 * al * be + 3 * al - 9 * be - 5))
    let q12sq := 32 * al * (2 * al * be ^ 2 + 2 * al * be + 3 * be + 2) ^ 2
    q11 * q22 - q12sq = 4 * (al * be + 1) * wf4VecDetNum al be := by sorry
