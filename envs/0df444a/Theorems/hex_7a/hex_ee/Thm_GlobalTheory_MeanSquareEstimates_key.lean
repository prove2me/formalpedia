-- Prove2me | Theorems.hex_7a.hex_ee.Thm_GlobalTheory_MeanSquareEstimates_key
-- name    : GlobalTheory.MeanSquareEstimates.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:13.817982+00:00
-- url     : https://prove2.me/theorems/7aeec45b-762d-4c97-b53c-a792d68d1a91
-- title:
--   Mean Square Estimates: key
-- statement:
--   The Mean Square Estimates construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinMeanSquareCuspForm.lean#L13-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinMeanSquareCuspForm.lean#L13-L40

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspForm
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
open GlobalTheory GlobalTheory.MeanSquareEstimates

theorem GlobalTheory.MeanSquareEstimates.key (k L : ℕ) (χ : ℤ → ℂ) (h : ℕ → ℂ) (hc : CF k L χ h) (C : ℝ)
    (hC : ∀ τ : ℍ, ‖qs h τ‖ ^ 2 * τ.im ^ k ≤ C) (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => ‖h n‖ ^ 2 * Real.exp (-4 * π * n * y)) ∧
      ∑' n : ℕ, ‖h n‖ ^ 2 * Real.exp (-4 * π * n * y) ≤ C / y ^ k := by sorry
