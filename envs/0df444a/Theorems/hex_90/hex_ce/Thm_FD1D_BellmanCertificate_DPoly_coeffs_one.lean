-- Prove2me | Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
-- name    : FD1D.BellmanCertificate.DPoly.coeffs_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:44:36.241669+00:00
-- url     : https://prove2.me/theorems/90ceba0e-f855-4ce3-a7b6-6a41292d6068
-- title:
--   DPoly: coeffs one
-- statement:
--   The DPoly construction uses the coeffs one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L63-L64
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L63-L64

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.coeffs_one [One R] :
    (1 : DPoly R).coeffs = [1] := by sorry

attribute [defeq] FD1D.BellmanCertificate.DPoly.coeffs_one
