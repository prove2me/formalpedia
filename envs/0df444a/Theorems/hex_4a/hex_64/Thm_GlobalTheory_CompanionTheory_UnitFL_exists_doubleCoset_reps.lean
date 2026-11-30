-- Prove2me | Theorems.hex_4a.hex_64.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_doubleCoset_reps
-- name    : GlobalTheory.CompanionTheory.UnitFL.exists_doubleCoset_reps
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:19.141333+00:00
-- url     : https://prove2.me/theorems/4a648fc1-0289-41f0-b75b-61bf837ad38c
-- title:
--   Unit FL: exists double Coset reps
-- statement:
--   The Unit FL construction uses the exists double Coset reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L11-L41

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section

theorem GlobalTheory.CompanionTheory.UnitFL.exists_doubleCoset_reps {G : Type*} [Group G] (H K : Subgroup G) (A : Set G)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, (∃ h ∈ H, ∃ κ ∈ K, a' = h * a * κ) → a = a') :
    ∃ R : Set G, A ⊆ R ∧ (∀ g, ∃ r ∈ R, ∃ h ∈ H, ∃ κ ∈ K, g = h * r * κ) ∧
      (∀ r ∈ R, ∀ r' ∈ R, (∃ h ∈ H, ∃ κ ∈ K, r' = h * r * κ) → r = r') := by sorry
