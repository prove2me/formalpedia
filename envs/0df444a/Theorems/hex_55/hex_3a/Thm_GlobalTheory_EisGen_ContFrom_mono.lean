-- Prove2me | Theorems.hex_55.hex_3a.Thm_GlobalTheory_EisGen_ContFrom_mono
-- name    : GlobalTheory.EisGen.ContFrom.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:55:28.131566+00:00
-- url     : https://prove2.me/theorems/553a4d3d-61be-5728-bf13-69294f27ca5b
-- title:
--   Cont From: mono
-- statement:
--   The Cont From construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ContFromConst.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ContFromConst.lean#L21-L23

import Mathlib
import Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ContFromConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open GlobalTheory GlobalTheory.EisGen
variable {G : Type} [TopologicalSpace G]

theorem GlobalTheory.EisGen.ContFrom.mono {ht : G → ℝ≥0} {σ₀ σ₁ : ℝ} {e : ℂ → G → ℂ} (h : ContFrom ht σ₀ e) (hσ : σ₀ ≤ σ₁) : ContFrom ht σ₁ e := by sorry
