-- Prove2me | Theorems.hex_d3.hex_d3.Thm_GlobalTheory_SchwartzExtend_extCLM_apply
-- name    : GlobalTheory.SchwartzExtend.extCLM_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:02:28.2568+00:00
-- url     : https://prove2.me/theorems/d3d3b7a4-412e-5adc-b6af-f253317e17cc
-- title:
--   Schwartz Extend: ext CLM apply
-- statement:
--   The Schwartz Extend construction uses the ext CLM apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzExtensionFromSubspace.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzExtensionFromSubspace.lean#L101-L104

import Mathlib
import Definitions.hex_04.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivSchwartzCompClmLe
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzExtensionFromSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchwartzExtend

theorem GlobalTheory.SchwartzExtend.extCLM_apply {Y F₁ F₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L₁ : Y →L[ℝ] F₁) (L₂ : Y →L[ℝ] F₂) (hL : ∀ y, ‖y‖ ≤ ‖L₁ y‖ + ‖L₂ y‖) (χ : 𝓢(F₂, ℂ))
    (φ : 𝓢(F₁, ℂ)) (y : Y) : extCLM L₁ L₂ hL χ φ y = φ (L₁ y) * χ (L₂ y) := by sorry
