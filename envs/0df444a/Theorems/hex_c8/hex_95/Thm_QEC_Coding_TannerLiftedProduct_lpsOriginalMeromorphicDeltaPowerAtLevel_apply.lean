-- Prove2me | Theorems.hex_c8.hex_95.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalMeromorphicDeltaPowerAtLevel_apply
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalMeromorphicDeltaPowerAtLevel_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:31:08.921309+00:00
-- url     : https://prove2.me/theorems/c895b890-7cd2-4b8b-ae26-b23e65bea9dc
-- title:
--   Tanner Lifted Product: lps Original Meromorphic Delta Power At Level apply
-- statement:
--   The restricted modular form has the literal original Delta-power values.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalMeromorphicModularRatio.lean#L328-L333
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalMeromorphicModularRatio.lean#L328-L333

import Definitions.hex_8b.hex_f3.Def_QEC_Coding_ExpanderCodes_LPSOriginalMeromorphicPoleClearing
import Definitions.hex_5d.hex_f4.Def_QEC_Coding_ExpanderCodes_LPSOriginalMeromorphicModularRatio
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalMeromorphicDeltaPowerAtLevel_apply
    (N k : ℕ) (τ : ℍ) :
    lpsOriginalMeromorphicDeltaPowerAtLevel N k τ = ModularForm.discriminant τ ^ k := by sorry
