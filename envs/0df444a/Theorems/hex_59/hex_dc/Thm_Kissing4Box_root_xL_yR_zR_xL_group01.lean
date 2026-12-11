-- Prove2me | Theorems.hex_59.hex_dc.Thm_Kissing4Box_root_xL_yR_zR_xL_group01
-- name    : Kissing4Box_root_xL_yR_zR_xL.group01
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:57.429215+00:00
-- url     : https://prove2.me/theorems/59dc3442-3cab-5e15-bbf5-611b8ccd7c3b
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 1
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 1. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem Kissing4Box_root_xL_yR_zR_xL.group01 :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 = poly_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .z).1 = poly_root0s0) ∧
  ((bisectPair rootPolyDegree poly_root0s0 .y).1 = poly_root0s0s0) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s0s0 .z).1 (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 .z).1 .y).1 .z).1 t_root0s0s0s0 = true) := by sorry
