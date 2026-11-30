-- Prove2me | Theorems.hex_84.hex_6d.Thm_GlobalTheory_SizeLeafCheck_leaf_bounds_of_log_sizes
-- name    : GlobalTheory.SizeLeafCheck.leaf_bounds_of_log_sizes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:08.228146+00:00
-- url     : https://prove2.me/theorems/846d63f0-ae92-56d7-8d4f-3ef6798fc773
-- title:
--   Size Leaf Check: leaf bounds of log sizes
-- statement:
--   The Size Leaf Check construction uses the leaf bounds of log sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L203-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L203-L237

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Indef Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.SizeLeafCheck
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}

theorem GlobalTheory.SizeLeafCheck.leaf_bounds_of_log_sizes (O : FunData K Df) [DecidableEq O.Sq] (C b : ℝ) (hL : 1 ≤ Real.log b) (hf : 1 ≤ O.f)
    (h0 : O.sv0 ∈ O.S0) (hq : ∀ q ∈ O.S0, IsPrimePow (O.qq q)) (hq0 : Real.log (O.qq O.sv0) ≤ Real.log b)
    (hS : ∑ q ∈ O.S0.erase O.sv0, Real.log (O.qq q) ≤ O.f * (20 * Real.log b + 2))
    (hc : ∀ q ∈ O.S0, O.cc q ≤ 2) (hc0 : O.cc O.sv0 ≤ 1) (hP : 45 * O.f * Real.log b ≤ O.PPF C b) :
    PrimePowerModuliSumBound O C b ∧ LeafCS O b := by sorry
