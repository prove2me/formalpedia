-- Prove2me | Theorems.hex_96.hex_12.Thm_GlobalTheory_RealPeriodCocycle_circleIntegrable_kernel
-- name    : GlobalTheory.RealPeriodCocycle.circleIntegrable_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:56:25.289322+00:00
-- url     : https://prove2.me/theorems/96120ca9-3b66-4d41-8b91-50afcc82b710
-- title:
--   Real Period Cocycle: circle Integrable kernel
-- statement:
--   The Real Period Cocycle construction uses the circle Integrable kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L106-L113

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

theorem GlobalTheory.RealPeriodCocycle.circleIntegrable_kernel (n : ℕ) (z : ℂ) : CircleIntegrable (fun w : ℂ =>
    (1 / (w - 0) ^ (n + 1)) • (Complex.exp (w * z) / (Complex.exp w - 1))) 0
      ((2 * n + 1) * π) := by sorry
