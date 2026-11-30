-- Prove2me | Theorems.hex_58.hex_bb.Thm_GlobalTheory_RightDerivSmooth_hasDerivAt_exp_entry
-- name    : GlobalTheory.RightDerivSmooth.hasDerivAt_exp_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:23.629132+00:00
-- url     : https://prove2.me/theorems/58bba57c-20bd-52bf-98d7-00b50582d0b1
-- title:
--   Right Deriv Smooth: has Deriv At exp entry
-- statement:
--   The Right Deriv Smooth construction uses the has Deriv At exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L60-L70

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ContDiff
open scoped Nat Topology
noncomputable section
open GlobalTheory GlobalTheory.RightDerivSmooth
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.RightDerivSmooth.hasDerivAt_exp_entry (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) i j) (X i j) 0 := by sorry
