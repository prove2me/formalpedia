-- Prove2me | Theorems.hex_d9.hex_0a.Thm_GlobalTheory_TorsionMapInj_qkToAk_injective
-- name    : GlobalTheory.TorsionMapInj.qkToAk_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:14:03.238955+00:00
-- url     : https://prove2.me/theorems/d90af98a-ea2e-5b2a-ae94-e7668581bf25
-- title:
--   Torsion Map Inj: qk To Ak injective
-- statement:
--   The Torsion Map Inj construction uses the qk To Ak injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkInjective.lean#L20-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/QkToAkInjective.lean#L20-L45

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionExtensionFieldTotalStatement
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LatticePartCongrOfPhiRel
import Definitions.hex_69.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsShiftGen
import Definitions.hex_b9.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartEqOfThetaOperatorEqStatement
import Definitions.hex_6a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionPairEqOfThetaOperatorRelStatement
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorsionMapInj

theorem GlobalTheory.TorsionMapInj.qkToAk_injective : Laws → Laws2 → QkToAkInjSt := by sorry
