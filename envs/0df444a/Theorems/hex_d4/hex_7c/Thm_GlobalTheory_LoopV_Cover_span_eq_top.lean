-- Prove2me | Theorems.hex_d4.hex_7c.Thm_GlobalTheory_LoopV_Cover_span_eq_top
-- name    : GlobalTheory.LoopV.Cover.span_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:39:54.810756+00:00
-- url     : https://prove2.me/theorems/d47c2721-6aee-54b9-ab7f-85b587d99308
-- title:
--   Cover: span eq top
-- statement:
--   The Cover construction uses the span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L141-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoveringSetExpLieLatticeRootGroup.lean#L141-L188

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem GlobalTheory.LoopV.Cover.span_eq_top (Λ : Submodule ℤ E) [DiscreteTopology Λ] (Ω₀ : Set E)
    (h : IsAddFundamentalDomain Λ Ω₀ μ) (hf : μ Ω₀ ≠ ⊤) :
    Submodule.span ℝ (Λ : Set E) = ⊤ := by sorry
