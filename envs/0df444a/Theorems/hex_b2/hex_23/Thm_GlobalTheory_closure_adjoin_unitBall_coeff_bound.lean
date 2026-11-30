-- Prove2me | Theorems.hex_b2.hex_23.Thm_GlobalTheory_closure_adjoin_unitBall_coeff_bound
-- name    : GlobalTheory.closure_adjoin_unitBall_coeff_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:04:42.691119+00:00
-- url     : https://prove2.me/theorems/b2232204-5887-4ddd-8079-9d4596eabe45
-- title:
--   Global Theory: closure adjoin unit Ball coeff bound
-- statement:
--   The Global Theory construction uses the closure adjoin unit Ball coeff bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClosureAdjoinUnitBallCoeffBound.lean#L6-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ClosureAdjoinUnitBallCoeffBound.lean#L6-L102

import Mathlib
import Definitions.hex_94.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureAdjoinUnitBallCoeffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.closure_adjoin_unitBall_coeff_bound : ∀ (l : ℕ) [Fact l.Prime] (F : IntermediateField ℚ_[l] (PadicAlgCl l)) (ζ : PadicAlgCl l), IsIntegral ℚ_[l] ζ → ∃ (n : ℕ) (C : ℝ), ∀ x ∈ closure (algebraMap (PadicAlgCl l) ℂ_[l] '' ((F ⊔ IntermediateField.adjoin ℚ_[l] {ζ} : IntermediateField ℚ_[l] (PadicAlgCl l)) : Set (PadicAlgCl l))), ‖x‖ ≤ 1 → ∃ c : Fin n → ℂ_[l], (∀ i, c i ∈ closure (algebraMap (PadicAlgCl l) ℂ_[l] '' (F : Set (PadicAlgCl l))) ∧ ‖c i‖ ≤ C) ∧ x = ∑ i, c i * (algebraMap (PadicAlgCl l) ℂ_[l] ζ) ^ (i : ℕ) := by sorry
