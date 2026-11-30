-- Prove2me | Theorems.hex_db.hex_29.Thm_GlobalTheory_EisM_chapterM_smooth
-- name    : GlobalTheory.EisM.chapterM_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:17:54.077481+00:00
-- url     : https://prove2.me/theorems/db29b436-33e0-584c-b06b-332624491aea
-- title:
--   Eis M: chapter M smooth
-- statement:
--   The Eis M construction uses the chapter M smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinaryEisensteinEigenfunctionalExists.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinaryEisensteinEigenfunctionalExists.lean#L26-L29

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedLvalueNeZeroEdgeStatement
import Definitions.hex_01.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenfunctionalAllCharactersOfAtkinLehnerStatement
import Definitions.hex_83.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MuModelProductValueNeZeroOfDepletedStatement
import Definitions.hex_c0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMuModelMeasureOfEigenfunctionalStatement
import Definitions.hex_bf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedNewformPrim
import Definitions.hex_8e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitRootSplit
import Definitions.hex_e5.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHeckeEigenfunctionalDepletedEisensteinNeZeStatement
import Definitions.hex_8b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharParityMulNeOneMulInvNeOneStatement
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothingIntegersTwoCharactersStatement
import Definitions.hex_e9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinaryEisensteinEigenfunctionalExists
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

theorem GlobalTheory.EisM.chapterM_smooth : ∀ (N l e : ℕ) (θ₁ θ₂ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ l), 0 < N → l.Prime →
    ¬ l ∣ N → 1 ≤ e → θ₁ ≠ 1 → θ₂ ≠ 1 → ∃ c d : ℕ, 1 < c ∧ 1 < d ∧ c.Coprime (6 * N * l) ∧ d.Coprime (6 * N * l) ∧
      (∀ z : ℂ, ‖z‖ = 1 → (c : ℂ) ^ e ≠ z) ∧ ∀ n₁ n₂ : ℤ, (n₁ = 1 ∨ n₁ = -1) →
        (d : ℂ) ^ 2 ≠ (d : ℂ) ^ (e + 1) * (θ₁ d ^ n₁ * ψ d ^ n₂) ∧ (d : ℂ) ^ 2 ≠ (d : ℂ) ^ (e + 1) * (θ₂ d ^ n₁ * ψ d ^ n₂) := by sorry
