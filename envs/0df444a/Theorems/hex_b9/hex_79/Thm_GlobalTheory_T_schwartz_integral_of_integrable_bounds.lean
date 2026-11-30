-- Prove2me | Theorems.hex_b9.hex_79.Thm_GlobalTheory_T_schwartz_integral_of_integrable_bounds
-- name    : GlobalTheory.T.schwartz_integral_of_integrable_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:35:13.92947+00:00
-- url     : https://prove2.me/theorems/b979f2a4-83f9-4485-bf0c-fee9b9cfe6f0
-- title:
--   T: schwartz integral of integrable bounds
-- statement:
--   The T construction uses the schwartz integral of integrable bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralOfIntegrableBoundsStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralOfIntegrableBoundsStatement.lean#L6-L14

import Mathlib
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBounds
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_integral_of_integrable_bounds : ∀ {D S : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace S] (ν : Measure S)
    (f : S → SchwartzMap D ℂ),
    (∀ (n : ℕ) (x : D), AEStronglyMeasurable (fun s => iteratedFDeriv ℝ n (f s) x) ν) →
    (∀ m n : ℕ, ∃ c : S → ℝ, Integrable c ν ∧ ∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
    ∃ G : SchwartzMap D ℂ, (∀ x, G x = ∫ s, f s x ∂ν) ∧
      (∀ (n : ℕ) (x : D), iteratedFDeriv ℝ n G x = ∫ s, iteratedFDeriv ℝ n (f s) x ∂ν) ∧
      ∀ (m n : ℕ) (c : S → ℝ), Integrable c ν → (∀ s, SchwartzMap.seminorm ℂ m n (f s) ≤ c s) →
        SchwartzMap.seminorm ℂ m n G ≤ ∫ s, c s ∂ν := by sorry
