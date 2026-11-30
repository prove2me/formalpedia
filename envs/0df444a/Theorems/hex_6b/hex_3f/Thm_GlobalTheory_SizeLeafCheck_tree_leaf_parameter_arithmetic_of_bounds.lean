-- Prove2me | Theorems.hex_6b.hex_3f.Thm_GlobalTheory_SizeLeafCheck_tree_leaf_parameter_arithmetic_of_bounds
-- name    : GlobalTheory.SizeLeafCheck.tree_leaf_parameter_arithmetic_of_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:58:44.815708+00:00
-- url     : https://prove2.me/theorems/6b3f6299-61f0-503a-b0f4-f5f5406a5969
-- title:
--   Size Leaf Check: tree leaf parameter arithmetic of bounds
-- statement:
--   The Size Leaf Check construction uses the tree leaf parameter arithmetic of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L66-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L66-L201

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
set_option maxHeartbeats 800000

theorem GlobalTheory.SizeLeafCheck.tree_leaf_parameter_arithmetic_of_bounds (O : FunData K Df) (C b : ℝ) (hC : 1 ≤ C) (h1 : leafHypothesesConst O) (h7 : LatticeConstantBound O b)
    (hb : (O.m : ℝ) * O.f * (O.N : ℝ) ^ 2 ≤ b) (hN : 80 * O.r ^ 4 ≤ O.N)
    (hL : 2 * Real.log (2 * C) ≤ Real.log b) : DegreeAndSizeBounds O C b := by sorry
