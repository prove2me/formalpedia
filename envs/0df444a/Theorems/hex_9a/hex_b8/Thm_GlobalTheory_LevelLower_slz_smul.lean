-- Prove2me | Theorems.hex_9a.hex_b8.Thm_GlobalTheory_LevelLower_slz_smul
-- name    : GlobalTheory.LevelLower.slz_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:37.838613+00:00
-- url     : https://prove2.me/theorems/9ab81343-a4a1-505c-abb8-6a643aea8fba
-- title:
--   Level Lower: slz smul
-- statement:
--   The Level Lower construction uses the slz smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffHeckeUOperatorLowersLevel.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoeffHeckeUOperatorLowersLevel.lean#L77-L79

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_6c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlashStatement
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetPropertiesStatement
import Definitions.hex_00.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUOperatorLowersLevel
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
open GlobalTheory GlobalTheory.LevelLower

theorem GlobalTheory.LevelLower.slz_smul (k : ℕ) (δ : M2) (c : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    slz k δ (fun τ => c * f τ) τ = c * slz k δ f τ := by sorry
