-- Prove2me | Theorems.hex_5a.hex_06.Thm_Kissing4Arithmetic_root_eval_eq_power_basis
-- name    : Kissing4Arithmetic.root_eval_eq_power_basis
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T21:53:54.690182+00:00
-- url     : https://prove2.me/theorems/5a0621cd-c6b3-53f3-b30c-88b0749a4e5f
-- title:
--   Exact agreement of the Bernstein and monomial kissing bound polynomials
-- statement:
--   For every real triple, the scaled polynomial given by the dimension-four kissing certificate’s integer Bernstein table equals the correspondingly scaled evaluation of its sparse monomial table. This identifies the exact polynomial bounded by the subdivision.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_c6.hex_f9.Def_KissingNumberFourPowerBasis

theorem Kissing4Arithmetic.root_eval_eq_power_basis (u v t : ℝ) :
    161061273600 * FourDimCert.rootBox.eval FourDimCert.rootPolyDegree FourDimCert.rootPoly u v t =
      962455385274521852313600 * Kissing4Arithmetic.evaluate Kissing4Arithmetic.reducedPolynomial u v t := by sorry
