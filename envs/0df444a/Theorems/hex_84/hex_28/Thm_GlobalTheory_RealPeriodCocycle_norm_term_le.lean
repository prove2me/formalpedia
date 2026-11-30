-- Prove2me | Theorems.hex_84.hex_28.Thm_GlobalTheory_RealPeriodCocycle_norm_term_le
-- name    : GlobalTheory.RealPeriodCocycle.norm_term_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:26:56.614494+00:00
-- url     : https://prove2.me/theorems/84288a0a-0bf1-4c68-837c-6cdf5cdf9ed5
-- title:
--   Real Period Cocycle: norm term le
-- statement:
--   The Real Period Cocycle construction uses the norm term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L174-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L174-L191

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle

theorem GlobalTheory.RealPeriodCocycle.norm_term_le {α : ℂ → ℂ} (hα : Differentiable ℂ α) {S C : ℝ}
    (hC : ∀ ζ ∈ Metric.sphere (0 : ℂ) (2 * Real.exp (2 * π * S)), ‖α ζ‖ ≤ C) (n : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ S) :
    ‖iteratedDeriv n α 0 * hurwitz n z‖ ≤ C * (2 * Real.exp (π * S)) * (1 / 2) ^ n := by sorry
