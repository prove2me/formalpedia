-- Prove2me | Theorems.hex_9a.hex_5d.Thm_Kissing4Box_root_xL_yR_zR_xL_group08
-- name    : Kissing4Box_root_xL_yR_zR_xL.group08
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:57.481058+00:00
-- url     : https://prove2.me/theorems/9a5d4f2b-91b2-5b63-a5b2-a59fa2bc902e
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 8
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 8. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_1d.hex_cb.Def_Kissing4_root_xL_yR_zR_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xL FourDimBranch_root_xL_yR_zR_xL.Checkpoint FourDimBranch_root_xL_yR_zR_xL.CheckCore

theorem Kissing4Box_root_xL_yR_zR_xL.group08 :
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1 .x).2 = poly_root1s1s1s1s1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root1s1s1s1s1s1s1 .x).2 = gram_root1s1s1s1s1s1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1 .x).1 (bisectPair rootGramDegree gram_root1s1s1s1s1s1s1s1 .x).1 t_root1s1s1s1s1s1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1s1s1s1s1s1 .x).2 = poly_root1s1s1s1s1s1s1s1s1) := by sorry
