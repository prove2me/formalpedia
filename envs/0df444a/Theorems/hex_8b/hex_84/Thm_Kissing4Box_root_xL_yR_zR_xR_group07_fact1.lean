-- Prove2me | Theorems.hex_8b.hex_84.Thm_Kissing4Box_root_xL_yR_zR_xR_group07_fact1
-- name    : Kissing4Box_root_xL_yR_zR_xR.group07_fact1
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:32:51.273076+00:00
-- url     : https://prove2.me/theorems/8b84e6fb-8414-5c1c-8d84-140fb14b88ce
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 7, exact check 1
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 7. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_aa.hex_27.Def_Kissing4_root_xL_yR_zR_xR
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yR_zR_xR FourDimBranch_root_xL_yR_zR_xR.Checkpoint FourDimBranch_root_xL_yR_zR_xR.CheckCore

theorem Kissing4Box_root_xL_yR_zR_xR.group07_fact1 :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root0s1s1s1s1s0s1s1 .y).1 (bisectPair rootGramDegree gram_root0s1s1s1s1s0s1s1 .y).1 t_root0s1s1s1s1s0s1s1s0 = true) := by sorry
