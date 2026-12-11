-- Prove2me | Theorems.hex_a9.hex_6a.Thm_FourDimCert_sign_root_xR_yR_zR
-- name    : FourDimCert.sign_root_xR_yR_zR
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:49:48.834306+00:00
-- url     : https://prove2.me/theorems/a96a5285-979a-5394-95c3-43de22ed5706
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xR_yR_zR :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x true) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x true) .y true) .z true)
    (.split .x
      (.split .y
        (.split .z
          (.split .x
            (.polynomial)
            (.split .y
              (.polynomial)
              (.polynomial)))
          (.polynomial))
        (.polynomial))
      (.polynomial)) = true := by sorry
