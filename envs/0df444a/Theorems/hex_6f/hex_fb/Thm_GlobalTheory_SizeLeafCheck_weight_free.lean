-- Prove2me | Theorems.hex_6f.hex_fb.Thm_GlobalTheory_SizeLeafCheck_weight_free
-- name    : GlobalTheory.SizeLeafCheck.weight_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:08.403147+00:00
-- url     : https://prove2.me/theorems/6ffb03c7-df39-5da5-88be-de5b9686f277
-- title:
--   Size Leaf Check: weight free
-- statement:
--   The Size Leaf Check construction uses the weight free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/DegenerateExamples/TreeLeafParameterArithmeticOfBounds.lean#L34-L36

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

theorem GlobalTheory.SizeLeafCheck.weight_free (O : FunData K Df) (C b : ℝ) : ¬ LeafWt { O with Bw := 0 } C b := by sorry
