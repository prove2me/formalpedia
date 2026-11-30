-- Prove2me | Theorems.hex_82.hex_7e.Thm_GlobalTheory_KZ_LevelOne_const_of_invariant_bounded
-- name    : GlobalTheory.KZ.LevelOne.const_of_invariant_bounded
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:44.732046+00:00
-- url     : https://prove2.me/theorems/827e9136-6932-4aa5-914b-ccf4712976e4
-- title:
--   Level One: const of invariant bounded
-- statement:
--   The Level One construction uses the const of invariant bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConstOfSlTwoIntInvariantBoundedUpperHalfPlane.lean#L14-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ConstOfSlTwoIntInvariantBoundedUpperHalfPlane.lean#L14-L47

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_0c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
open UpperHalfPlane ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOne

theorem GlobalTheory.KZ.LevelOne.const_of_invariant_bounded :
    ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs → (∀ γ : SL(2, ℤ), ∀ z ∈ Hs, φ (mob (ofSL γ) z) = φ z) →
      (∃ M t : ℝ, ∀ z ∈ Hs, t < z.im → ‖φ z‖ ≤ M) → ∃ c : ℂ, ∀ z ∈ Hs, φ z = c := by sorry
