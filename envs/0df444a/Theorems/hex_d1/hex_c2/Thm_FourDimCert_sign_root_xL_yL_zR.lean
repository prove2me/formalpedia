-- Prove2me | Theorems.hex_d1.hex_c2.Thm_FourDimCert_sign_root_xL_yL_zR
-- name    : FourDimCert.sign_root_xL_yL_zR
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:49:50.955262+00:00
-- url     : https://prove2.me/theorems/d1c2c773-1859-5964-a610-7e4e15f9fae6
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[-1,\frac{-1}{4}]\times[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[-1,\frac{-1}{4}]\times[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xL_yL_zR :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y false) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y false) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y false) .z true)
    (.split .x
      (.split .y
        (.polynomial)
        (.split .z
          (.split .y
            (.polynomial)
            (.polynomial))
          (.polynomial)))
      (.split .z
        (.split .y
          (.split .x
            (.polynomial)
            (.outsideOrder))
          (.polynomial))
        (.polynomial))) = true := by sorry
