-- Prove2me | Theorems.hex_83.hex_a8.Thm_GlobalTheory_Dec_slice_apply
-- name    : GlobalTheory.Dec.slice_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:01:39.834261+00:00
-- url     : https://prove2.me/theorems/83a8db56-1a01-55d4-9945-7284fc94ef16
-- title:
--   Dec: slice apply
-- statement:
--   The Dec construction uses the slice apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L286-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L286-L292

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec
open Classical

theorem GlobalTheory.Dec.slice_apply (I : AutInst) (f : I.GA → ℂ) (x : I.GA) (v : InfinitePlace I.F) (g : UJ (I.ε v)) :
    slice I f x v (uMat g) = f (x * (Pi.mulSingle v g, 1)) := by sorry
