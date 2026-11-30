-- Prove2me | Theorems.hex_cc.hex_99.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFieldLocalOrder_integral_nonnegative
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalFieldLocalOrder_integral_nonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T08:01:38.547601+00:00
-- url     : https://prove2.me/theorems/cc994e0c-a4d2-418a-99fc-e1af71e0e3f2
-- title:
--   Tanner Lifted Product: lps Original Field Local Order integral nonnegative
-- statement:
--   Every actual integral element of the original zero normalization chart has no local pole.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalLocalMeromorphicOrder.lean#L178-L183
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalLocalMeromorphicOrder.lean#L178-L183

import Definitions.hex_8d.hex_e6.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactMeromorphicFunctionField
import Definitions.hex_66.hex_69.Def_QEC_Coding_AlgebraicGeometry_Places_MeromorphicGerms
import Definitions.hex_d1.hex_a9.Def_QEC_Coding_ExpanderCodes_LPSOriginalGenericCompactDifferentialComparison
import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms Filter Topology
noncomputable section
variable (N : ℕ) [NeZero N] (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalLocalChartGermTopology
variable (hpos : 0 < N)
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_125
local notation "K" => lpsOriginalGeneratedFunctionField N hpos
local notation "J" => FractionRing (Polynomial ℂ)
local notation "P" => Polynomial ℂ
local notation "L" => LPSOriginalCompactMeromorphicGermRing N hN
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_131
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_132
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_133
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_135
attribute [local instance] QEC.Coding.TannerLiftedProduct._p2m_local_instance_4f02bb1b4c_136

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalFieldLocalOrder_integral_nonnegative
    (x : LPSOriginalFilledCurve N)
    (hj : 0 ≤ lpsOriginalFieldLocalOrder N hN hpos x (algebraMap P K Polynomial.X))
    (a : integralClosure P K) : 0 ≤ lpsOriginalFieldLocalOrder N hN hpos x a.val := by sorry
