-- Prove2me | Theorems.hex_72.hex_73.Thm_GlobalTheory_EisM_zv_unit_of_isCoprime
-- name    : GlobalTheory.EisM.zv_unit_of_isCoprime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:14:05.864255+00:00
-- url     : https://prove2.me/theorems/72736c86-e386-594c-b1b2-26a2942db11d
-- title:
--   Eis M: zv unit of is Coprime
-- statement:
--   The Eis M construction uses the zv unit of is Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHeckeEigenfunctionalDepletedEisensteinNeZe.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHeckeEigenfunctionalDepletedEisensteinNeZe.lean#L24-L29

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedLvalueNeZeroEdgeStatement
import Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHeckeEigenfunctionalOfDepletedEigenformStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_0b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeFunctionIsModularFormCoeffSeqStatement
import Definitions.hex_75.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeRootsNePrimePowMulRootOfUnityStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformPropertiesStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansionStatement
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinValuesAtZeroStatement
import Definitions.hex_47.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedEisensteinProductValueNeZeroOfRankinStatement
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGammaZeroPartitionWeightStatement
import Definitions.hex_09.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHeckeEigenfunctionalDepletedEisensteinNeZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.zv_unit_of_isCoprime {L : ℕ} {d : ℤ} (h : IsCoprime d (L : ℤ)) : IsUnit (d : ZMod L) := by sorry
