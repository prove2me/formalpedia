-- Prove2me | Theorems.hex_7e.hex_9f.Thm_UpperTheory_V_Z_J_D_typePS2
-- name    : UpperTheory.V.Z.J.D.typePS2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T17:11:48.921144+00:00
-- url     : https://prove2.me/theorems/7e9f6f35-033e-50a3-a8e5-2da28ae9fc8e
-- title:
--   D: type PS2
-- statement:
--   The D construction uses the type PS2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/ExistsChars.lean#L63-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/TeichmullerParts/SubalgebraIntegrality/ExistsChars.lean#L63-L118

import Definitions.hex_b4.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_TowerRallisLemma
import Definitions.hex_e2.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IsSubquotientOfHasSupport
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_MonoOfMemSumList
import Definitions.hex_2f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointEigenDecomposition
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharsOfTameLpDim
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Definitions.hex_ec.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecOfRecLiteralStatement
import Definitions.hex_b0.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_TeichmullerParts_SubalgebraIntegrality_ExistsChars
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped commutatorElement
set_option synthInstance.maxHeartbeats 200000
open UpperTheory.V.Z.J.D UpperTheory.V.Z.J.D.prime_not_mem_section_base_place

theorem UpperTheory.V.Z.J.D.typePS2 :
    TypePS2 := by sorry
