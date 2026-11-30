-- Prove2me | Theorems.hex_ca.hex_d3.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalMeromorphicValuationRing_isDiscreteValuationRing
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalMeromorphicValuationRing_isDiscreteValuationRing
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:58:31.145148+00:00
-- url     : https://prove2.me/theorems/cad3c944-352d-4766-9f16-8b38eccf7890
-- title:
--   Tanner Lifted Product: lps Original Meromorphic Valuation Ring is Discrete Valuation Ring
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Meromorphic Valuation Ring is Discrete Valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationLocalRings.lean#L380-L386
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalNormalizationLocalRings.lean#L380-L386

import Definitions.hex_b1.hex_b5.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationComplexPoints
import Definitions.hex_92.hex_21.Def_QEC_Coding_AlgebraicGeometry_Places_ValuationCentres
import Definitions.hex_c3.hex_0f.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationLocalRings
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms
open QEC.Coding.AlgebraicGeometry.ValuationCentres
noncomputable section
variable (N : ℕ) [NeZero N] (hpos : 0 < N) (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_22
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_27
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_28
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_29
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_30
local notation "IC0" => lpsOriginalComplexNormalZeroChart N hpos
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_59
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_60
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_112
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_82cf6a41b6_113

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalMeromorphicValuationRing_isDiscreteValuationRing
    (x : LPSOriginalFilledCurve N) :
    IsDiscreteValuationRing
      (AddValuation.toValuation (lpsOriginalFieldLocalOrder N hN hpos x)).valuationSubring := by sorry
