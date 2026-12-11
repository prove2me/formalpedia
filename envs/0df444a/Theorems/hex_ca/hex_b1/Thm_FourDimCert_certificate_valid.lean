-- Prove2me | Theorems.hex_ca.hex_b1.Thm_FourDimCert_certificate_valid
-- name    : FourDimCert.certificate_valid
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:43:47.14652+00:00
-- url     : https://prove2.me/theorems/cab1dda1-abcd-58b4-96fa-2851594796a6
-- title:
--   The dimension-four Bernstein subdivision certificate checks
-- statement:
--   In the exact subdivision of $[-1,1/2]^3$, each recorded terminal box passes its specified test. A polynomial leaf has only nonpositive reduced-polynomial Bernstein coefficients. A Gram leaf has only negative Gram determinant coefficients. An ordering leaf has disjoint coordinate intervals that exclude the prescribed order.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.certificate_valid :
  Bernstein.checkTree FourDimCert.rootPolyDegree
    FourDimCert.rootGramDegree FourDimCert.rootBox FourDimCert.rootPoly
    FourDimCert.rootGram FourDimCert.certTree = true := by sorry
