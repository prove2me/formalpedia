-- Prove2me | Theorems.hex_82.hex_af.Thm_GlobalTheory_FlagFrame_stepIncl_single
-- name    : GlobalTheory.FlagFrame.stepIncl_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:00:25.319508+00:00
-- url     : https://prove2.me/theorems/82af5d40-bc77-50d1-bfd0-44703862fde1
-- title:
--   Flag Frame: step Incl single
-- statement:
--   The Flag Frame construction uses the step Incl single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L50-L56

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

theorem GlobalTheory.FlagFrame.stepIncl_single (i : Fin n) (j : Fin i) :
    stepIncl i *ᵥ (incl (Fin i) Unit *ᵥ Pi.single j 1) = Pi.single (Fin.castLE i.2.le j) 1 := by sorry
