-- Prove2me | Theorems.hex_97.hex_00.Thm_UpperTheory_V_Z_J_D_flath
-- name    : UpperTheory.V.Z.J.D.flath
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:41:20.649889+00:00
-- url     : https://prove2.me/theorems/9700c765-a99c-59b3-9ac5-fcab4641834a
-- title:
--   D: flath
-- statement:
--   The D construction uses the flath property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PrimeNotMemSectionBasePlace.lean#L501-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/PrimeNotMemSectionBasePlace.lean#L501-L521

import Definitions.hex_15.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_UnramifiedTrivialInertialType
import Definitions.hex_4e.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PlaceBetween
import Definitions.hex_43.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasWeightAtOfTensorDualIntertwiner
import Definitions.hex_67.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_InjectiveInfinitePlaceOfEmbAtSplitPlaces
import Definitions.hex_3f.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MemMaximalCompactOfUnderEq
import Definitions.hex_b5.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IsUnramifiedAtTotallyRealOfInertiaLeRestrictionR
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLevelFixedVectorsDefiniteUnitaryEqProdStatement
import Definitions.hex_4e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntegralFixedVectorsEqOneAlmostAll
import Definitions.hex_a5.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_PrimeNotMemSectionBasePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.UnitaryBC UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.CaseU
open UpperTheory.V.W (Plc Lp HidaSetting Vl)
open UpperTheory.V.HV (Coef)
open UpperTheory.V.Z.Mult (Cp)
open UpperTheory.V.Z.J.D
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000

theorem UpperTheory.V.Z.J.D.flath :
    IsotS → Step → BoxIrr → PiIrr → SchurGL → InfDim → WtEx → SecS → Flath := by sorry
