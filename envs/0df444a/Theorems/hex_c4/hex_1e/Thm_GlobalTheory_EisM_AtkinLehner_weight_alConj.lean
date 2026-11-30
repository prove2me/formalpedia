-- Prove2me | Theorems.hex_c4.hex_1e.Thm_GlobalTheory_EisM_AtkinLehner_weight_alConj
-- name    : GlobalTheory.EisM.AtkinLehner.weight_alConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:39:04.793585+00:00
-- url     : https://prove2.me/theorems/c41e8fde-91bf-5e6f-ba36-c0d22e474d2d
-- title:
--   Atkin Lehner: weight al Conj
-- statement:
--   The Atkin Lehner construction uses the weight al Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperators.lean#L235-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerIntertwinesHeckeOperators.lean#L235-L252

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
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
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
variable {N l : ℕ} {a b c d : ℤ}

theorem GlobalTheory.EisM.AtkinLehner.weight_alConj (χ : DirichletCharacter ℂ N) (h : (N : ℤ) * a * d - l * b * c = 1) (hN : 0 < N) (hl : 0 < l)
    (m : ℕ) (hm : m.Coprime N) (δ : M2) (hdet : δ.det = m) (hδ : ((N * l : ℕ) : ℤ) ∣ δ 1 0) :
    ch χ (δ 0 0) = ch χ m * ch χ⁻¹ (alConj N l a b c d δ 0 0) := by sorry
