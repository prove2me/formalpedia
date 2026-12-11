-- Prove2me | Theorems.hex_97.hex_b3.Thm_Kissing4Box_root_xL_yL_zL_xL_group07
-- name    : Kissing4Box_root_xL_yL_zL_xL.group07
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:25.317064+00:00
-- url     : https://prove2.me/theorems/97b38038-c5da-5abe-9a56-32534000866d
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 7
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 7. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xL.group07 :
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1s1s1s1 .x).2 (bisectPair rootGramDegree gram_root1s1s1s1s1s1 .x).2 t_root1s1s1s1s1s1s1 = true) := by sorry
