-- Prove2me | Theorems.hex_4c.hex_d3.Thm_P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_two_61652167550a
-- name    : P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_two_61652167550a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:23:44.144516+00:00
-- url     : https://prove2.me/theorems/4cd3a5ad-18b1-5ed5-bf6d-00e99c3e7507
-- title:
--   P2 M Global Theory USep Ev G Theta Val fam B two 61652167550a: P2 M Global Theory USep Ev G Theta Val fam B two 61652167550a
-- statement:
--   The P2 M Global Theory USep Ev G Theta Val fam B two 61652167550a construction uses the P2 M Global Theory USep Ev G Theta Val fam B two 61652167550a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGeneratorValuesScalarMulLocalUnit.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGeneratorValuesScalarMulLocalUnit.lean#L54-L57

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

theorem P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_two_61652167550a (D : DegPre V₁) : D.famφB 0 2 = D.famφB 0 3 := by sorry

alias «GlobalTheory».«USep».«EvG».«ThetaVal».«famφB_two» := P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_two_61652167550a
