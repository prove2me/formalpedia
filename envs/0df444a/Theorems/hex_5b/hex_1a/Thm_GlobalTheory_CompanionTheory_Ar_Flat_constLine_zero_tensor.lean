-- Prove2me | Theorems.hex_5b.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_constLine_zero_tensor
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.constLine_zero_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:06.247281+00:00
-- url     : https://prove2.me/theorems/5b1a15b0-912a-54c5-9cd8-20eae2755ed6
-- title:
--   Flat: const Line zero tensor
-- statement:
--   The Flat construction uses the const Line zero tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyPlaceWeight.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IntersectionFamilyPlaceWeight.lean#L14-L16

import Mathlib
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_6a.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsEqMulMultOfUnits
import Definitions.hex_eb.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyFlatTwistStatement
import Definitions.hex_fe.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GreenCurrentIntegralFormulaStatement
import Definitions.hex_0a.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatHermUnitConstantStatement
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_ba.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilyPlaceWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.constLine_zero_tensor {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    (constLine (ι := ι) 0).tensor (constLine 0) = constLine 0 := by sorry
