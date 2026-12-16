-- Prove2me | Theorems.hex_a8.hex_3c.Thm_GlobalTheory_SiegRev_isIntegralElem_of_forall
-- name    : GlobalTheory.SiegRev.isIntegralElem_of_forall
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:42:21.465194+00:00
-- url     : https://prove2.me/theorems/a83cb796-f3b4-55b0-be90-17b94060efcf
-- title:
--   Sieg Rev: is Integral Elem of forall
-- statement:
--   The Sieg Rev construction uses the is Integral Elem of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantPowEqUnitMulSymmetricFunction.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantPowEqUnitMulSymmetricFunction.lean#L21-L30

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_02.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsDegreeFactorialPrimitiveUStatement
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFamiliesThetaSymmetricMinMemberCompare
import Definitions.hex_1a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInAllCompleteDVRNormalNoetherianStatement
import Definitions.hex_6e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCdvrDominating
import Definitions.hex_c9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonScaleThetaConstantsAtTraitStatement
import Definitions.hex_95.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantPowEqUnitMulSymmetricFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegRev

theorem GlobalTheory.SiegRev.isIntegralElem_of_forall {V K : Type} [CommRing V] [Field K] (i : V →+* K) {x : K}
    (h : ∀ W : ValuationSubring K, (∀ v, i v ∈ W) → x ∈ W) : i.IsIntegralElem x := by sorry
