-- Prove2me | Theorems.hex_6b.hex_ee.Thm_Kissing4Box_root_xL_yL_zL_xR_group04
-- name    : Kissing4Box_root_xL_yL_zL_xR.group04
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:28.357044+00:00
-- url     : https://prove2.me/theorems/6bee84bb-0885-5cdd-9de3-2de5f44073c6
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 4
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 4. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xR.group04 :
  ((bisectPair rootPolyDegree poly_root1s1 .x).1 = poly_root1s1s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s0 .y).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).1 .y).1 t_root1s1s0s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s0 .y).2 = poly_root1s1s0s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s0s1 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).2 .z).2 .x).1 .y).2 .z).1 t_root1s1s0s1s0 = true) := by sorry
