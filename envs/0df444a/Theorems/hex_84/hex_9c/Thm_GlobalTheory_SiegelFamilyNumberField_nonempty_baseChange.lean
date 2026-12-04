-- Prove2me | Theorems.hex_84.hex_9c.Thm_GlobalTheory_SiegelFamilyNumberField_nonempty_baseChange
-- name    : GlobalTheory.SiegelFamilyNumberField.nonempty_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:54:08.744071+00:00
-- url     : https://prove2.me/theorems/849c55d8-a73e-50a4-b51d-84cb0a370192
-- title:
--   Siegel Family Number Field: nonempty base Change
-- statement:
--   The Siegel Family Number Field construction uses the nonempty base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSiegelFamilyOverNumberField.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSiegelFamilyOverNumberField.lean#L25-L46

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_13.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptySiegelFamilyOverArithmeticBaseStatement
import Definitions.hex_76.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilyLocalisedCyclotomicIntegers
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrime
import Definitions.hex_b2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverBaseChangeAndFiniteRestrict
import Definitions.hex_79.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubePolAbelianScheme
import Definitions.hex_ff.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSiegelFamilyOverNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.SiegelFamilyNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open NumberField Polynomial

theorem GlobalTheory.SiegelFamilyNumberField.nonempty_baseChange {h k : ℕ} {o B : Type} [CommRing o] [CommRing B] {ζ : o}
    (F : _root_.GlobalTheory.ZM.SFam h k ζ)
    (j : o →+* B) (hinj : Function.Injective j) : Nonempty (_root_.GlobalTheory.ZM.SFam h k (j ζ)) := by sorry
