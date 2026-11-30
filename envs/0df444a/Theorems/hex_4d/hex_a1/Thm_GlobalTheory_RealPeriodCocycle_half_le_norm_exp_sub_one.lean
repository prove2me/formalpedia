-- Prove2me | Theorems.hex_4d.hex_a1.Thm_GlobalTheory_RealPeriodCocycle_half_le_norm_exp_sub_one
-- name    : GlobalTheory.RealPeriodCocycle.half_le_norm_exp_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:27:52.047067+00:00
-- url     : https://prove2.me/theorems/4da19d05-299d-4427-869a-34b5758adf97
-- title:
--   Real Period Cocycle: half le norm exp sub one
-- statement:
--   The Real Period Cocycle construction uses the half le norm exp sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L11-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L11-L55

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

theorem GlobalTheory.RealPeriodCocycle.half_le_norm_exp_sub_one (n : ℕ) {w : ℂ} (hw : ‖w‖ = (2 * n + 1) * π) :
    1 / 2 ≤ ‖Complex.exp w - 1‖ := by sorry
