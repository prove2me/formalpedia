-- Prove2me | Theorems.hex_d0.hex_c7.Thm_GlobalTheory_TauPeriod_hasSum_cf_mul_ex
-- name    : GlobalTheory.TauPeriod.hasSum_cf_mul_ex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:26.002285+00:00
-- url     : https://prove2.me/theorems/d0c7047d-09ff-4ad7-9575-a78819a2dab0
-- title:
--   Tau Period: has Sum cf mul ex
-- statement:
--   The Tau Period construction uses the has Sum cf mul ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecay.lean#L77-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasSumFourierSeriesOfExpDecay.lean#L77-L149

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_ed.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumFourierSeriesOfExpDecay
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
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.hasSum_cf_mul_ex {g : ℕ} (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (hper : ∀ (j : Fin g) z, f (z + Pi.single j 1) = f z)
    (hdec : ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n : Fin g → ℤ,
      ‖cf f n‖ ≤ M * Real.exp (-(2 * π * R) * l1 n)) (z : Fin g → ℂ) :
    HasSum (fun n : Fin g → ℤ => cf f n * ex n z) (f z) := by sorry
