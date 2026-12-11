-- Prove2me | Theorems.hex_b7.hex_f4.Thm_FourDimCert_sign_root_xL_yL_zL_xR
-- name    : FourDimCert.sign_root_xL_yL_zL_xR
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:57:14.087053+00:00
-- url     : https://prove2.me/theorems/b7f45711-ecfb-54c0-aa72-f3c9838605f1
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[\frac{-5}{8},\frac{-1}{4}]\times[-1,\frac{-1}{4}]\times[-1,\frac{-1}{4}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[\frac{-5}{8},\frac{-1}{4}]\times[-1,\frac{-1}{4}]\times[-1,\frac{-1}{4}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xL_yL_zL_xR :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y false) .z false) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y false) .z false) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y false) .z false) .x true)
    (.split .y
      (.split .x
        (.split .z
          (.outsideGram)
          (.polynomial))
        (.outsideOrder))
      (.split .z
        (.split .y
          (.polynomial)
          (.outsideOrder))
        (.split .x
          (.split .y
            (.polynomial)
            (.split .z
              (.polynomial)
              (.polynomial)))
          (.split .x
            (.polynomial)
            (.split .y
              (.outsideOrder)
              (.polynomial)))))) = true := by sorry
