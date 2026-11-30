-- Prove2me | Theorems.hex_94.hex_e6.Thm_PositivityTheory_jumpWindows_HaarPairing_pair
-- name    : PositivityTheory.jumpWindows.HaarPairing.pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:27:11.417276+00:00
-- url     : https://prove2.me/theorems/94e64f28-1a8d-5cf0-b672-843f4253bb9c
-- title:
--   Haar Pairing: pair
-- statement:
--   The Haar Pairing construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L40-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/HaarPairing.lean#L40-L75

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_a2.hex_e6.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HaarPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.HaarPairing
open scoped FourierTransform RealInnerProductSpace Real SchwartzMap

theorem PositivityTheory.jumpWindows.HaarPairing.pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (β : V →L[ℝ] V →L[ℝ] ℝ) (hβ : ∀ y, (∀ x, β x y = 0) → y = 0) :
    ∃ T A : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ x y, β x y = 2 * π * ⟪T x, A y⟫ := by sorry
