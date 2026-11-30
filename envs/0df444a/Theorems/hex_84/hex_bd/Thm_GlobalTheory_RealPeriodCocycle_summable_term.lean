-- Prove2me | Theorems.hex_84.hex_bd.Thm_GlobalTheory_RealPeriodCocycle_summable_term
-- name    : GlobalTheory.RealPeriodCocycle.summable_term
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:40.629285+00:00
-- url     : https://prove2.me/theorems/84bdd61d-259d-44ca-a74f-55a3b444014a
-- title:
--   Real Period Cocycle: summable term
-- statement:
--   The Real Period Cocycle construction uses the summable term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L193-L198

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

theorem GlobalTheory.RealPeriodCocycle.summable_term {α : ℂ → ℂ} (hα : Differentiable ℂ α) (z : ℂ) :
    Summable fun n : ℕ => iteratedDeriv n α 0 * hurwitz n z := by sorry
