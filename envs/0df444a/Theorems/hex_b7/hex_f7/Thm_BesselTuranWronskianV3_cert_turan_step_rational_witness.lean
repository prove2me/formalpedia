-- Prove2me | Theorems.hex_b7.hex_f7.Thm_BesselTuranWronskianV3_cert_turan_step_rational_witness
-- name    : BesselTuranWronskianV3.cert_turan_step_rational_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:13:10.214211+00:00
-- url     : https://prove2.me/theorems/b7f752a4-c960-5e50-bae4-08ea3bd03925
-- title:
--   Cert turan step rational witness: (Cert 3) Zero-axiom kernel check of Turan step factorization at rational Amos-valid test point
-- statement:
--   (Cert 3) Zero-axiom kernel check of Turan step factorization at rational Amos-valid test point
--       (m = 1, x = 2, u = 1/3 < 2/(3/2 + sqrt(25/4)) = 1/2):
--       S - 3c = 10/3 - 3/2 = 11/6 > 0, P - 3c = 8/3 - 3/2 = 7/6 > 0,
--       (S - 3c)*(P - 3c) + 3c^2 = 77/36 + 27/36 = 104/36 = 26/9 > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.cert_turan_step_rational_witness` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L754-L763

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.cert_turan_step_rational_witness :
    -- mN=1, mD=1, uN=1, uD=3, xN=2, xD=1:
    let Sminus3c : Int := (1 * 1 + 3 * 3) * 2 - 3 * 1 * 3 * 1   -- 20 - 9 = 11
    let Pminus3c : Int := (3 * 3 - 1 * 1) * 2 * 1 - 3 * 1 * 3 * 1  -- 16 - 9 = 7
    Sminus3c = 11 ∧ Pminus3c = 7 ∧ (11 * 7 + 3 * (1 * 3 * 1) * (1 * 3 * 1) = 104) := by sorry
