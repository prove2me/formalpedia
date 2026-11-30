-- Prove2me | Theorems.hex_d2.hex_fe.Thm_GlobalTheory_summable_norm_and_tsum_prod_fintype
-- name    : GlobalTheory.summable_norm_and_tsum_prod_fintype
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:46.187801+00:00
-- url     : https://prove2.me/theorems/d2fe36c5-514d-59c9-82c7-74f1777d2569
-- title:
--   Global Theory: summable norm and tsum prod fintype
-- statement:
--   The Global Theory construction uses the summable norm and tsum prod fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricSeriesMultiIndex.lean#L27-L38

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
noncomputable section

theorem GlobalTheory.summable_norm_and_tsum_prod_fintype (κ α : Type) [Fintype κ] (f : κ → α → ℂ)
    (hf : ∀ k, Summable fun a => ‖f k a‖) :
    (Summable fun m : κ → α => ‖∏ k, f k (m k)‖) ∧
      ∑' m : κ → α, ∏ k, f k (m k) = ∏ k, ∑' a, f k a := by sorry
