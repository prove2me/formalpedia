-- Prove2me | Theorems.hex_c3.hex_6f.Thm_GlobalTheory_RealPeriodCocycle_hurwitz_add_one
-- name    : GlobalTheory.RealPeriodCocycle.hurwitz_add_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:23.136521+00:00
-- url     : https://prove2.me/theorems/c36f1086-3c9d-451c-81f1-a8aa1377a084
-- title:
--   Real Period Cocycle: hurwitz add one
-- statement:
--   The Real Period Cocycle construction uses the hurwitz add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L115-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean#L115-L140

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

theorem GlobalTheory.RealPeriodCocycle.hurwitz_add_one (n : ℕ) (z : ℂ) :
    hurwitz n (z + 1) = hurwitz n z + (n.factorial : ℂ)⁻¹ * z ^ n := by sorry
