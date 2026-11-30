-- Prove2me | Theorems.hex_92.hex_0d.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_mul
-- name    : FD1D.BellmanCertificate.DPoly.evalCoeffs_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:03.955151+00:00
-- url     : https://prove2.me/theorems/920d75fe-4d2d-5003-9f42-e75cb45a2a11
-- title:
--   DPoly: eval Coeffs mul
-- statement:
--   The DPoly construction uses the eval Coeffs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L128-L141
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L128-L141

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.evalCoeffs_mul [Zero R] [Add R] [Mul R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (x : S) (p q : List R) :
    evalCoeffs f x (mulCoeffs p q) =
      evalCoeffs f x p * evalCoeffs f x q := by sorry
