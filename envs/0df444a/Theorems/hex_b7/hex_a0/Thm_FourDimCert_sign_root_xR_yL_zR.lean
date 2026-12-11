-- Prove2me | Theorems.hex_b7.hex_a0.Thm_FourDimCert_sign_root_xR_yL_zR
-- name    : FourDimCert.sign_root_xR_yL_zR
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:49:51.210407+00:00
-- url     : https://prove2.me/theorems/b7a04a1c-73fb-51ca-85f1-74e55642378c
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[\frac{-1}{4},\frac{1}{2}]\times[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[\frac{-1}{4},\frac{1}{2}]\times[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xR_yL_zR :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y false) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y false) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y false) .z true)
    (.split .y
      (.outsideOrder)
      (.split .y
        (.outsideOrder)
        (.polynomial))) = true := by sorry
