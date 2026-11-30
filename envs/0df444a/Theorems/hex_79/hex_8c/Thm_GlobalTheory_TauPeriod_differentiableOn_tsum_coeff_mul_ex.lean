-- Prove2me | Theorems.hex_79.hex_8c.Thm_GlobalTheory_TauPeriod_differentiableOn_tsum_coeff_mul_ex
-- name    : GlobalTheory.TauPeriod.differentiableOn_tsum_coeff_mul_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:58.967476+00:00
-- url     : https://prove2.me/theorems/798c527c-590d-50c4-8e78-68bf288fe4af
-- title:
--   Tau Period: differentiable On tsum coeff mul ex
-- statement:
--   The Tau Period construction uses the differentiable On tsum coeff mul ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnSummableFourierSeries.lean#L10-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnSummableFourierSeries.lean#L10-L53

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnSummableFourierSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section

theorem GlobalTheory.TauPeriod.differentiableOn_tsum_coeff_mul_ex : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ} {V : Set E} (d : (Fin g → ℤ) → E → ℂ), IsOpen V → (∀ n, DifferentiableOn ℂ (d n) V) → (∀ K ⊆ V, IsCompact K → ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n, ∀ b ∈ K, ‖d n b‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) → DifferentiableOn ℂ (fun P : Pt E g => ∑' n, d n P.1 * ex n P.2) (cov V g) ∧ ∀ P : Pt E g, P.1 ∈ V → Summable (fun n => d n P.1 * ex n P.2) := by sorry
