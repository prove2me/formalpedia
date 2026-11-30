-- Prove2me | Theorems.hex_c4.hex_eb.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerBase_isFractionRing
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerBase_isFractionRing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T02:13:57.823436+00:00
-- url     : https://prove2.me/theorems/c4eb3dcf-18c5-4c39-89c1-d3bfe0300dbd
-- title:
--   Tanner Lifted Product: lps Original Integer Base is Fraction Ring
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Base is Fraction Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerAffineModel.lean#L393-L433
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerAffineModel.lean#L393-L433

import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integral
import Definitions.hex_7d.hex_87.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerAffineModel
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerBase_isFractionRing :
    letI := lpsOriginalIntegerBaseFractionMap.toAlgebra
    IsFractionRing (Polynomial ℤ) (FractionRing (Polynomial ℚ)) := by sorry
