-- Prove2me | Theorems.hex_c3.hex_c1.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalLevelPhasePolynomial_product
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalLevelPhasePolynomial_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T00:17:30.234044+00:00
-- url     : https://prove2.me/theorems/c3c1508a-4b53-4002-81c3-f7c457e2b7bd
-- title:
--   Tanner Lifted Product: lps Original Level Phase Polynomial product
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Level Phase Polynomial product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCuspPhaseResidue.lean#L344-L350
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalCuspPhaseResidue.lean#L344-L350

import Definitions.hex_00.hex_59.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModularEquation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.KummerExtension
import Definitions.hex_a7.hex_41.Def_QEC_Coding_ExpanderCodes_LPSOriginalCuspPhaseResidue
set_option autoImplicit false
open Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalLevelPhasePrime_isMaximal
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalLevelPhaseResidue_field

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalLevelPhasePolynomial_product (N : ℕ) (hN : 0 < N) :
    (Polynomial.X^N - Polynomial.C (1 : lpsOriginalLevelPhaseRing N)) =
      ∏ i ∈ Finset.range N, (Polynomial.X -
        Polynomial.C ((lpsOriginalLevelPrimitivePhase N hN)^i)) := by sorry
