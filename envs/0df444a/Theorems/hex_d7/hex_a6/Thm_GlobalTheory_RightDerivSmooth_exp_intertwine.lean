-- Prove2me | Theorems.hex_d7.hex_a6.Thm_GlobalTheory_RightDerivSmooth_exp_intertwine
-- name    : GlobalTheory.RightDerivSmooth.exp_intertwine
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:51.381573+00:00
-- url     : https://prove2.me/theorems/d7a6e912-8386-539c-871c-7e27e0f2c846
-- title:
--   Right Deriv Smooth: exp intertwine
-- statement:
--   The Right Deriv Smooth construction uses the exp intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RightDerivativeSmoothOnIndefiniteUnitaryGroup.lean#L16-L33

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

theorem GlobalTheory.RightDerivSmooth.exp_intertwine (Y Z H : Matrix (Fin n) (Fin n) ℂ) (h : Y * H = H * Z) :
    NormedSpace.exp Y * H = H * NormedSpace.exp Z := by sorry
