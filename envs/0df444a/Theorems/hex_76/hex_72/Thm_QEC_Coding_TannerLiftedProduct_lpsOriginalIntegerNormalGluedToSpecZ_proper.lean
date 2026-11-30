-- Prove2me | Theorems.hex_76.hex_72.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerNormalGluedToSpecZ_proper
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalGluedToSpecZ_proper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:00:08.450953+00:00
-- url     : https://prove2.me/theorems/7672c889-1272-4dc4-9d68-93f5d1ce4e36
-- title:
--   Tanner Lifted Product: lps Original Integer Normal Glued To Spec Z proper
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Normal Glued To Spec Z proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L1149-L1155
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L1149-L1155

import Definitions.hex_eb.hex_a1.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerModelCharts
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped UpperHalfPlane MatrixGroups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerNormalGluedToSpecZ_proper
    (N : ℕ) [NeZero N] (hN : 0<N) :
    IsProper (lpsOriginalIntegerNormalGluedToSpecZ N hN) := by sorry
