-- Prove2me | Theorems.hex_4a.hex_36.Thm_GlobalTheory_CompanionTheory_UnitFL_tsum_match
-- name    : GlobalTheory.CompanionTheory.UnitFL.tsum_match
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:34.764743+00:00
-- url     : https://prove2.me/theorems/4a36ce7d-5eb2-42e7-bb8d-beba41524e3c
-- title:
--   Unit FL: tsum match
-- statement:
--   The Unit FL construction uses the tsum match property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L43-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L43-L64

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

theorem GlobalTheory.CompanionTheory.UnitFL.tsum_match {α β : Type*} (Rα : Set α) (Rβ : Set β) (T : Set β) (hT : T ⊆ Rβ) (φ : β → α)
    (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) (hφ : Set.InjOn φ T) (hm : ∀ t ∈ T, φ t ∈ Rα)
    (hf : ∀ a ∈ Rα, f a ≠ 0 → a ∈ φ '' T) (hg : ∀ b ∈ Rβ, g b ≠ 0 → b ∈ T)
    (hfg : ∀ t ∈ T, f (φ t) = g t) :
    ∑' a : Rα, f a = ∑' b : Rβ, g b := by sorry
