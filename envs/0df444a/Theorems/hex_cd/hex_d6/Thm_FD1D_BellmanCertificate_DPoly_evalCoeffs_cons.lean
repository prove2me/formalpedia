-- Prove2me | Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
-- name    : FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:44:51.106618+00:00
-- url     : https://prove2.me/theorems/cdd671a4-0327-4f79-95d9-49fcac086fca
-- title:
--   DPoly: eval Coeffs cons
-- statement:
--   The DPoly construction uses the eval Coeffs cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L85-L87
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L85-L87

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.evalCoeffs_cons [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) (a : R) (p : List R) :
    evalCoeffs f x (a :: p) = f a + x * evalCoeffs f x p := by sorry

attribute [defeq] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
