-- Prove2me | Theorems.hex_8e.hex_65.Thm_GlobalTheory_FlagFrame_stepIdx_injective
-- name    : GlobalTheory.FlagFrame.stepIdx_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:56.199347+00:00
-- url     : https://prove2.me/theorems/8e6560c0-2b2b-4109-b5d6-10937194aab6
-- title:
--   Flag Frame: step Idx injective
-- statement:
--   The Flag Frame construction uses the step Idx injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L18-L23

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {n : ℕ}

theorem GlobalTheory.FlagFrame.stepIdx_injective (i : Fin n) : Function.Injective (stepIdx i) := by sorry
