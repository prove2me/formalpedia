-- Prove2me | Theorems.hex_8c.hex_b1.Thm_GlobalTheory_EisM_ZEdge_norm_b_sq
-- name    : GlobalTheory.EisM.ZEdge.norm_b_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:01:58.640849+00:00
-- url     : https://prove2.me/theorems/8cb16cb2-c1e4-42e0-b08c-a1beaf76b441
-- title:
--   ZEdge: norm b sq
-- statement:
--   The ZEdge construction uses the norm b sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedLvalueNeZeroEdge.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TwistedLvalueNeZeroEdge.lean#L75-L78

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_39.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesNeZeroReGeOneOfPositivityStatement
import Definitions.hex_d5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelationsStatement
import Definitions.hex_05.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionFunctionInjectiveOfPolynomialGrowthStatement
import Definitions.hex_88.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormLseriesExtendsEntireStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_ae.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspFormStatement
import Definitions.hex_59.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformEigenvalueEqCharMulConjStatement
import Definitions.hex_a8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSqStatement
import Definitions.hex_3f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedLvalueNeZeroEdge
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.ZEdge

theorem GlobalTheory.EisM.ZEdge.norm_b_sq (e n : ℕ) {M : ℕ} (φ : DirichletCharacter ℂ M) (g : ℕ → ℂ) :
    ‖φ n * g n / (n : ℂ) ^ e‖ ^ 2 ≤ ‖g n‖ ^ 2 / (n : ℝ) ^ (2 * e) := by sorry
