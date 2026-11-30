-- Prove2me | Theorems.hex_b8.hex_eb.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussAffineOrder_baseChangeEquiv_root
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalGaussAffineOrder_baseChangeEquiv_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T04:16:49.626127+00:00
-- url     : https://prove2.me/theorems/b8eb3547-1bdc-48b8-9cb7-eed8f845fa93
-- title:
--   Tanner Lifted Product: lps Original Gauss Affine Order base Change Equiv root
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Gauss Affine Order base Change Equiv root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGaussLocalOrder.lean#L482-L488
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalGaussLocalOrder.lean#L482-L488

import Definitions.hex_5f.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalCoprimeModularReduction
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Dedekind
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Definitions.hex_71.hex_70.Def_QEC_Coding_ExpanderCodes_LPSOriginalGaussLocalOrder
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalGaussPrime_isPrime
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalGaussPrime_principal
open scoped TensorProduct

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalGaussAffineOrder_baseChangeEquiv_root
    (N : ℕ) [NeZero N] (hN : 0 < N) (p : ℕ) [Fact p.Prime] :
    lpsOriginalGaussAffineOrder_baseChangeEquiv N hN p
      (1 ⊗ₜ[Polynomial ℤ] AdjoinRoot.root (lpsOriginalIntegerPolynomial N hN)) =
    AdjoinRoot.root (lpsOriginalGaussPolynomial N hN p) := by sorry
