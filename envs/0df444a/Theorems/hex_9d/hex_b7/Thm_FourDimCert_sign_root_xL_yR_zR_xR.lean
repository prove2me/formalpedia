-- Prove2me | Theorems.hex_9d.hex_b7.Thm_FourDimCert_sign_root_xL_yR_zR_xR
-- name    : FourDimCert.sign_root_xL_yR_zR_xR
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:56:20.633899+00:00
-- url     : https://prove2.me/theorems/9db7c31c-84dc-54da-8aa4-03708c0930ec
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[\frac{-5}{8},\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[\frac{-5}{8},\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]\times[\frac{-1}{4},\frac{1}{2}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xL_yR_zR_xR :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true) .x true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true) .x true)
    (.split .x
      (.split .y
        (.split .z
          (.polynomial)
          (.polynomial))
        (.split .z
          (.polynomial)
          (.split .y
            (.polynomial)
            (.split .z
              (.polynomial)
              (.split .x
                (.split .y
                  (.polynomial)
                  (.split .z
                    (.polynomial)
                    (.split .y
                      (.polynomial)
                      (.split .z
                        (.polynomial)
                        (.split .y
                          (.polynomial)
                          (.split .x
                            (.outsideGram)
                            (.split .x
                              (.split .z
                                (.polynomial)
                                (.outsideGram))
                              (.polynomial))))))))
                (.polynomial))))))
      (.polynomial)) = true := by sorry
