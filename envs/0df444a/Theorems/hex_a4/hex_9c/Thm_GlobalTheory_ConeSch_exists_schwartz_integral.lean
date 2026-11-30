-- Prove2me | Theorems.hex_a4.hex_9c.Thm_GlobalTheory_ConeSch_exists_schwartz_integral
-- name    : GlobalTheory.ConeSch.exists_schwartz_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:28.763389+00:00
-- url     : https://prove2.me/theorems/a49ccb99-a866-4e82-b1a6-8f142e233ddf
-- title:
--   Cone Sch: exists schwartz integral
-- statement:
--   The Cone Sch construction uses the exists schwartz integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralOfIntegrableBounds.lean#L10-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralOfIntegrableBounds.lean#L10-L66

import Mathlib
import Definitions.hex_b9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzIteratedIntegral
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ConeSch

theorem GlobalTheory.ConeSch.exists_schwartz_integral : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace S] (ν : Measure S)
    (f : S → SchwartzMap D ℂ),
    (∀ (n : ℕ) (x : D), AEStronglyMeasurable (fun s => iteratedFDeriv ℝ n (f s) x) ν) →
    (∀ m n : ℕ, ∃ c : S → ℝ, Integrable c ν ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    ∃ G : SchwartzMap D ℂ, (∀ x, G x = ∫ s, f s x ∂ν) ∧
      (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n G x = ∫ s, iteratedFDeriv ℝ n (f s) x ∂ν) ∧
      ∀ (m n : ℕ) (c : S → ℝ), Integrable c ν → (∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
        SchwartzMap.seminorm ℂ m n G ≤ ∫ s, c s ∂ν := by sorry
