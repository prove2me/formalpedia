-- Prove2me | Theorems.hex_67.hex_2a.Thm_GlobalTheory_mean_zero_comp_smul_of_periodic
-- name    : GlobalTheory.mean_zero_comp_smul_of_periodic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:33:46.202112+00:00
-- url     : https://prove2.me/theorems/672af994-5c4b-4639-8e1d-314061c65566
-- title:
--   Global Theory: mean zero comp smul of periodic
-- statement:
--   The Global Theory construction uses the mean zero comp smul of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanZeroCompSmulPeriodicFundamentalDomain.lean#L8-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanZeroCompSmulPeriodicFundamentalDomain.lean#L8-L61

import Mathlib
import Definitions.hex_db.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeanFundamentalDomainEqOfPeriodic
import Definitions.hex_1e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanZeroCompSmulPeriodicFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory

theorem GlobalTheory.mean_zero_comp_smul_of_periodic :
    ∀ (n : Type) [Fintype n] (L : AddSubgroup (n → ℝ)) [Countable L] (D : Set (n → ℝ)) (k : (n → ℝ) → ℂ) (q : ℝ), 0 < q → MeasureTheory.IsAddFundamentalDomain L D MeasureTheory.volume → 0 < MeasureTheory.volume D → MeasureTheory.volume D < ⊤ → Continuous k → (∃ C : ℝ, ∀ s, ‖k s‖ ≤ C) → (∀ p ∈ L, ∀ s, k (s + p) = k s) → ∫ s in D, k s = 0 → ∀ (L₁ : AddSubgroup (n → ℝ)) [Countable L₁] (D₁ : Set (n → ℝ)), MeasureTheory.IsAddFundamentalDomain L₁ D₁ MeasureTheory.volume → MeasureTheory.volume D₁ < ⊤ → (∀ p ∈ L₁, ∀ s, k (q • (s + p)) = k (q • s)) → ∫ s in D₁, k (q • s) = 0 := by sorry
