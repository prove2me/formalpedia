-- Prove2me | Theorems.hex_58.hex_a6.Thm_P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_one_77395f514831
-- name    : P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_one_77395f514831
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:21:55.159982+00:00
-- url     : https://prove2.me/theorems/58a68004-ce0c-5f21-a601-41941a7a1884
-- title:
--   P2 M Global Theory USep Ev G Theta Val fam B one 77395f514831: P2 M Global Theory USep Ev G Theta Val fam B one 77395f514831
-- statement:
--   The P2 M Global Theory USep Ev G Theta Val fam B one 77395f514831 construction uses the P2 M Global Theory USep Ev G Theta Val fam B one 77395f514831 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGeneratorValuesScalarMulLocalUnit.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGeneratorValuesScalarMulLocalUnit.lean#L47-L52

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseWith
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_c3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFromBase
import Definitions.hex_1d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGeneric
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_a3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGeneratorValuesScalarMulLocalUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.EvG GlobalTheory.USep.EvG.ThetaVal
open GlobalTheory.USep.EvG
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁]

theorem P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_one_77395f514831 (D : DegPre V₁) : D.famφB 0 1 = 𝟙 _ := by sorry

alias «GlobalTheory».«USep».«EvG».«ThetaVal».«famφB_one» := P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_one_77395f514831
