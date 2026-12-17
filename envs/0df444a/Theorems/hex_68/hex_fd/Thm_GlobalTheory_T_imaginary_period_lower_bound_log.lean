-- Prove2me | Theorems.hex_68.hex_fd.Thm_GlobalTheory_T_imaginary_period_lower_bound_log
-- name    : GlobalTheory.T.imaginary_period_lower_bound_log
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:50:40.841134+00:00
-- url     : https://prove2.me/theorems/68fdea3f-c663-5175-a549-304253beb2da
-- title:
--   T: imaginary period lower bound log
-- statement:
--   The T construction uses the imaginary period lower bound log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLogStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ImaginaryPeriodLowerBoundLogStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_3d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLogStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.imaginary_period_lower_bound_log : ∀ (n a d : ℕ) (τ : (Fin n → ℂ) → Fin d → Fin d → ℂ), DifferentiableOn ℂ τ (logDom n a) → (∀ s ∈ logDom n a, ∀ v : Fin d → ℝ, v ≠ 0 → 0 < (∑ i, ∑ j, (v i : ℂ) * τ s i j * (v j : ℂ)).im) → ∃ (c : ℝ) (k : ℕ), 0 < c ∧ ∀ s ∈ logDom n a, ‖logExp a s‖ ≤ 1 / 2 → ∀ v : Fin d → ℝ, c * ‖v‖ ^ 2 ≤ (1 + ‖s‖) ^ k * (∑ i, ∑ j, (v i : ℂ) * τ s i j * (v j : ℂ)).im := by sorry
