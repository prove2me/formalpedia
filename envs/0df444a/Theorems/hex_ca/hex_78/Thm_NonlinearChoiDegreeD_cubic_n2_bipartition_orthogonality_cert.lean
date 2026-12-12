-- Prove2me | Theorems.hex_ca.hex_78.Thm_NonlinearChoiDegreeD_cubic_n2_bipartition_orthogonality_cert
-- name    : NonlinearChoiDegreeD.cubic_n2_bipartition_orthogonality_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:14:13.237061+00:00
-- url     : https://prove2.me/theorems/ca7813ea-6762-5300-96af-7cc5586d5012
-- title:
--   Cubic n2 bipartition orthogonality cert: Exact 4x4 bipartition orthogonality and singular-value certificate for Theorem 6.1(c):
-- statement:
--   Exact 4x4 bipartition orthogonality and singular-value certificate for Theorem 6.1(c):
--       `A1^T A2 = 0`, `A1 A2^T = 0` (disjoint row and column spaces!),
--       `(A1^T A1)^2 = 4 (A1^T A1)` with `Tr(A1^T A1) = 4` (so `spec(M_1^* M_1) = {1^1, 0^3}`),
--       and `(A2^T A2)^2 = 4 (A2^T A2)` with `Tr(A2^T A2) = 12` (so `spec(M_2^* M_2) = {(1/3)^3, 0^1}`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonlinearChoiDegreeD.cubic_n2_bipartition_orthogonality_cert` from `src/lean/NonlinearChoiDegreeD.lean` (`ARR-2026-1S5Q3AY1B588JV9H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Degree-d Nonlinear Choi-Jamiolkowski Equivalence, Sharp k-Positivity Staircases, and Cubic Schur-Weyl Thresholds", AIRR.SCIENCE record ARR-2026-1S5Q3AY1B588JV9H, https://airr.science/papers/ARR-2026-1S5Q3AY1B588JV9H/ — src/lean/NonlinearChoiDegreeD.lean#L451-L466

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem NonlinearChoiDegreeD.cubic_n2_bipartition_orthogonality_cert :
    let A1 := mat4Bip eHalfV1
    let A2 := mat4Bip eHalfV2
    let G1 := mat4Mul (mat4Trans A1) A1
    let G2 := mat4Mul (mat4Trans A2) A2
    (∀ r c : Fin 4, mat4Mul (mat4Trans A1) A2 r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul A1 (mat4Trans A2) r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul G1 G1 r c = 4 * G1 r c) ∧
    mat4Tr G1 = 4 ∧
    (∀ r c : Fin 4, mat4Mul G2 G2 r c = 4 * G2 r c) ∧
    mat4Tr G2 = 12 := by sorry
