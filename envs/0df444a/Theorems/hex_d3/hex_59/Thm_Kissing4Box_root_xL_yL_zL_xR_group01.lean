-- Prove2me | Theorems.hex_d3.hex_59.Thm_Kissing4Box_root_xL_yL_zL_xR_group01
-- name    : Kissing4Box_root_xL_yL_zL_xR.group01
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:27.740843+00:00
-- url     : https://prove2.me/theorems/d3596658-ad1f-566f-843f-97bdad56a0fa
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 1
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 1. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_4c.hex_99.Def_Kissing4_root_xL_yL_zL_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xR FourDimBranch_root_xL_yL_zL_xR.Checkpoint FourDimBranch_root_xL_yL_zL_xR.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xR.group01 :
  ((bisectPair rootPolyDegree (FastOuterSupport.toPlanes poly) .y).1 = poly_root0) ∧
  ((bisectPair rootGramDegree (FastOuterSupport.toPlanes gram) .y).1 = gram_root0) ∧
  ((bisectPair rootPolyDegree poly_root0 .x).1 = poly_root0s0) ∧
  ((bisectPair rootGramDegree gram_root0 .x).1 = gram_root0s0) := by sorry
