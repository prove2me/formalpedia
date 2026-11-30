-- Prove2me | Theorems.hex_bb.hex_ac.Thm_GlobalTheory_SchwInt_continuous_iteratedFDeriv_apply
-- name    : GlobalTheory.SchwInt.continuous_iteratedFDeriv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:04:30.144085+00:00
-- url     : https://prove2.me/theorems/bbac4ae2-c881-4dfe-af0d-b9fab76b699f
-- title:
--   Schw Int: continuous iterated FDeriv apply
-- statement:
--   The Schw Int construction uses the continuous iterated FDeriv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L35-L38

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt

theorem GlobalTheory.SchwInt.continuous_iteratedFDeriv_apply {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] {G : P → SchwartzMap V ℂ} (hG : Continuous G) (n : ℕ) (x : V) :
    Continuous fun p => iteratedFDeriv ℝ n (G p) x := by sorry
