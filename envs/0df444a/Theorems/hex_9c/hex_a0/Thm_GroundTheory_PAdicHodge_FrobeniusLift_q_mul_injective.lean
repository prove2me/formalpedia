-- Prove2me | Theorems.hex_9c.hex_a0.Thm_GroundTheory_PAdicHodge_FrobeniusLift_q_mul_injective
-- name    : GroundTheory.PAdicHodge.FrobeniusLift.q_mul_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:01:31.595505+00:00
-- url     : https://prove2.me/theorems/9ca0db03-6163-5c49-967d-8bc0ab6d9c36
-- title:
--   Frobenius Lift: q mul injective
-- statement:
--   The Frobenius Lift construction uses the q mul injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L630-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeFrobenius.lean#L630-L632

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}

theorem GroundTheory.PAdicHodge.FrobeniusLift.q_mul_injective : Function.Injective fun n : ℤ => (F.q : ℤ) * n := by sorry
