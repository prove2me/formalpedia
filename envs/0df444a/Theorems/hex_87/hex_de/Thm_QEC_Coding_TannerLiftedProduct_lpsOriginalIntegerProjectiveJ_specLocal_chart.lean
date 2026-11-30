-- Prove2me | Theorems.hex_87.hex_de.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalIntegerProjectiveJ_specLocal_chart
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJ_specLocal_chart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T03:01:40.921197+00:00
-- url     : https://prove2.me/theorems/87dee3e6-3e33-4d33-836f-c4299dc64ead
-- title:
--   Tanner Lifted Product: lps Original Integer Projective J spec Local chart
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Integer Projective J spec Local chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L885-L901
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalIntegerProperModel.lean#L885-L901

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

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerProjectiveJ_specLocal_chart
    (R : Type) [CommRing R] [IsLocalRing R]
    (f : Spec (.of R) ⟶ lpsOriginalIntegerProjectiveJLine) :
    ∃ (b : Bool) (g : Spec (.of R) ⟶ Spec (.of (Polynomial ℤ))),
      g ≫ lpsOriginalIntegerProjectiveJChartMap b = f := by sorry
