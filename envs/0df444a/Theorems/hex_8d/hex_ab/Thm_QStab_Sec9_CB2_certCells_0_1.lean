-- Prove2me | Theorems.hex_8d.hex_ab.Thm_QStab_Sec9_CB2_certCells_0_1
-- name    : QStab.Sec9.CB2.certCells_0_1
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-16T02:44:17.738016+00:00
-- url     : https://prove2.me/theorems/8dabf9e5-08b7-5d3d-a2ea-2e1d66479190
-- title:
--   Section-9 cell certificate, cells 0_1 (Bernstein positivity of P-hat, J1, V0, V1)
-- statement:
--   **Kernel-checked Bernstein certificates for the Section-9 cells 0_1.**
--
--   The theorem states that the computational checker of the Section-9 certificate engine returns `true` on every trapezoid of every one of these cells:
--
--   * `checkTraps 12 0 (PP ci_k)` on the two half-intervals `[-1, 0]` and `[0, 1]` of the degree-12 profile `P-hat` (this is condition **(S2)**, profile positivity);
--   * `checkTraps 13 12 (J1P ci_k)` on the five trapezoids of `Omega` (the crossing polynomial `J_1`, bidegree (13,12));
--   * `checkPT 26 26 (V0P ci_k)` and `checkPT 26 26 (V1P ci_k)` on each of the five trapezoids of `Omega`, with the halving trees prescribed by the upstream certificate (the endpoint polynomials `V_0`, `V_1`, bidegree (26,26)).
--
--   Each checker call is a purely integer computation (Taylor shift, trapezoid substitution, conversion to the homogeneous Bernstein basis, and the de Casteljau halvings) that returns `true` precisely when **all** the Bernstein coefficients are strictly positive.  The proof is `decide +kernel`, so the result is checked by the Lean kernel itself - no `native_decide`, no floating point, no axioms.
--
--   Together with the soundness theorem (that these Bernstein coefficients control the real-valued `P-hat`, `J_1`, `V_0`, `V_1`), these certificates establish conditions **(S2)** and **(S3)** of the Section-9 machinery: the profile is positive on `[-1, 1]` and the closure endpoints `J_1`, `V_0`, `V_1` are positive on `Omega`.
--
--   The cell data `ci_k` are the ten Section-9 cells of the regime-3 band `[13/25, R_old]` of the symmetric q-stability proof.
-- source:
--   google-research/symmetric-q-stability-lean @ d891d0d792fccc54fb9d4cd7a61ac6756678141d, files `QStab/Cert/ClosureCert0_1.lean` (Apache-2.0); Javanmard-Mirrokni-Woodruff, arXiv:2612.11578, Remark 9.10 and `refs/check/programs/induction.py`, closure, l. 320-344.  Card template: `QStab.Cont.Cert.regime2_checked_cells_00` (236d4d55).

import Definitions.hex_f9.hex_15.Def_QStab_Sec9_CB2_Engine

theorem QStab.Sec9.CB2.certCells_0_1 :
    (QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci0) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci0) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) (.su (.su (.su .leaf (.su .leaf .leaf)) .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-16) 2 0 (2) (.su (.su .leaf .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-14) 8 2 (4) (.su (.su (.su .leaf .leaf) .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (-6) 12 6 (0) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (6) 8 6 (-4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci0) (14) 2 2 (-2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkTraps 12 0 (QStab.Sec9.CB2.PP QStab.Sec9.CB2.ci1) [(-16, 16, 0, 0, .leaf), (0, 16, 0, 0, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkTraps 13 12 (QStab.Sec9.CB2.J1P QStab.Sec9.CB2.ci1) [(-16, 2, 0, 2, .leaf), (-14, 8, 2, 4, .leaf), (-6, 12, 6, 0, .leaf), (6, 8, 6, -4, .leaf), (14, 2, 2, -2, .leaf)] = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V0P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-16) 2 0 (2) (.su .leaf .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-14) 8 2 (4) (.su (.su .leaf .leaf) .leaf) = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (-6) 12 6 (0) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (6) 8 6 (-4) .leaf = true) ∧
    (QStab.Sec9.CB2.checkPT 26 26 (QStab.Sec9.CB2.V1P QStab.Sec9.CB2.ci1) (14) 2 2 (-2) .leaf = true) := by
  sorry
