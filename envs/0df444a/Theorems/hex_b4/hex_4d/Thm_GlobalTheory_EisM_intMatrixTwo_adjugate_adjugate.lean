-- Prove2me | Theorems.hex_b4.hex_4d.Thm_GlobalTheory_EisM_intMatrixTwo_adjugate_adjugate
-- name    : GlobalTheory.EisM.intMatrixTwo_adjugate_adjugate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:10:03.161822+00:00
-- url     : https://prove2.me/theorems/b44d6379-8cdd-564e-8021-44f9159ef701
-- title:
--   Eis M: int Matrix Two adjugate adjugate
-- statement:
--   The Eis M construction uses the int Matrix Two adjugate adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RightGamma0CosetDecompositionAdjugateHeckeT.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RightGamma0CosetDecompositionAdjugateHeckeT.lean#L16-L18

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_65.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperatorStatement
import Definitions.hex_24.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RightGamma0CosetDecompositionAdjugateHeckeT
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
open GlobalTheory GlobalTheory.EisM

theorem GlobalTheory.EisM.intMatrixTwo_adjugate_adjugate (δ : M2) : δ.adjugate.adjugate = δ := by sorry
