-- Prove2me | Theorems.hex_86.hex_93.Thm_GlobalTheory_glue_smooth_of_compactSupport
-- name    : GlobalTheory.glue_smooth_of_compactSupport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:29.481229+00:00
-- url     : https://prove2.me/theorems/8693b423-56c6-5bfd-912b-bf2c55679e11
-- title:
--   Global Theory: glue smooth of compact Support
-- statement:
--   The Global Theory construction uses the glue smooth of compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlueSmoothOfCompactSupport.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GlueSmoothOfCompactSupport.lean#L12-L41

import Mathlib
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_42.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DixmierMalliavinLie
import Definitions.hex_c4.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransChartSymmApply
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Orb
open scoped Topology ContDiff Manifold
noncomputable section
open GlobalTheory

theorem GlobalTheory.glue_smooth_of_compactSupport : ∀ (H : Type) [TopologicalSpace H] (X : Type) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (c : H → X) (f : H → ℂ), Continuous c →
    HasCompactSupport f →
    (∀ a, ∃ V : Set X, IsOpen V ∧ c a ∈ V ∧ ∃ Φ : X → ℂ, ContDiffOn ℝ ∞ Φ V ∧
      ∀ g, c g ∈ V → f g = Φ (c g)) →
    ∃ Φ : X → ℂ, ContDiff ℝ ∞ Φ ∧ ∀ g, f g = Φ (c g) := by sorry
