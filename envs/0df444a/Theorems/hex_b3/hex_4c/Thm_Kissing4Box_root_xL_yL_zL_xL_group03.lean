-- Prove2me | Theorems.hex_b3.hex_4c.Thm_Kissing4Box_root_xL_yL_zL_xL_group03
-- name    : Kissing4Box_root_xL_yL_zL_xL.group03
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:25:25.415821+00:00
-- url     : https://prove2.me/theorems/b34c728a-b11c-5045-9fa9-f466f7faebe9
-- title:
--   Exact arithmetic for a dimension-four kissing certificate box, group 3
-- statement:
--   For the indicated sub-box of the dimension-four kissing bound, these exact computations verify the specified coefficient equalities and sign tests in group 3. The coefficient tables represent successive Bernstein subdivisions of the fixed rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_14.hex_15.Def_Kissing4_root_xL_yL_zL_xL
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Bernstein FourDimCert FourDimBranch_root_xL_yL_zL_xL FourDimBranch_root_xL_yL_zL_xL.Checkpoint FourDimBranch_root_xL_yL_zL_xL.CheckCore

theorem Kissing4Box_root_xL_yL_zL_xL.group03 :
  ((bisectPair rootGramDegree gram_root1s1 .y).2 = gram_root1s1s1) ∧
  (checkIntegerTree rootPolyDegree rootGramDegree (bisectPair rootPolyDegree poly_root1s1s1 .z).1 (bisectPair rootGramDegree gram_root1s1s1 .z).1 t_root1s1s1s0 = true) ∧
  ((bisectPair rootPolyDegree poly_root1s1s1 .z).2 = poly_root1s1s1s1) ∧
  ((bisectPair rootGramDegree gram_root1s1s1 .z).2 = gram_root1s1s1s1) := by sorry
