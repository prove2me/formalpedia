-- Prove2me | Theorems.hex_89.hex_ab.Thm_GlobalTheory_LiftSys_good_of_isAbelianScheme
-- name    : GlobalTheory.LiftSys.good_of_isAbelianScheme
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:39.166825+00:00
-- url     : https://prove2.me/theorems/89abe0e5-6b2b-56d8-95bc-e9af93b54c11
-- title:
--   Lift Sys: good of is Abelian Scheme
-- statement:
--   The Lift Sys construction uses the good of is Abelian Scheme property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodForSquareZeroLiftClassificationOfAbelianSche.lean#L21-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodForSquareZeroLiftClassificationOfAbelianSche.lean#L21-L53

import Mathlib
import Definitions.hex_67.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SurjectiveOfIsPullbackSqZero
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFunctionsAreConstantAbelianSchemeNoetheriaStatement
import Definitions.hex_63.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDifferentialsFromGlobalFormsStatement
import Definitions.hex_62.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StructureSheafComparisonInjective
import Definitions.hex_86.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodForSquareZeroLiftClassificationOfAbelianSche
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.LiftSys GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LiftSys

theorem GlobalTheory.LiftSys.good_of_isAbelianScheme : CrystallineSmoothLift → AbelianHodgeDeRham → ∀ (R : Type) [CommRing R]
    [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A →
    SmoothOfRelativeDimension g A.hom → Good A.hom := by sorry
