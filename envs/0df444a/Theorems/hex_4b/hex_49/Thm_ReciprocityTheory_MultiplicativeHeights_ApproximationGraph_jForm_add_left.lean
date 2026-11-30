-- Prove2me | Theorems.hex_4b.hex_49.Thm_ReciprocityTheory_MultiplicativeHeights_ApproximationGraph_jForm_add_left
-- name    : ReciprocityTheory.MultiplicativeHeights.ApproximationGraph.jForm_add_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T11:01:29.947586+00:00
-- url     : https://prove2.me/theorems/4b493097-16d9-4961-b83f-60d0ca561f70
-- title:
--   Approximation Graph: j Form add left
-- statement:
--   The Approximation Graph construction uses the j Form add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxGraphC.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ApproxGraphC.lean#L12-L14

import Definitions.hex_ca.hex_77.Def_ReciprocityTheory_SemistableReduction_ApproxGraphB
import Definitions.hex_56.hex_15.Def_ReciprocityTheory_SemistableReduction_ApproxGraphC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.ApproximationGraph
open ComplexConjugate

theorem ReciprocityTheory.MultiplicativeHeights.ApproximationGraph.jForm_add_left (p : ℕ) {r : ℕ} (x x' y : Fin r → ℂ) :
    jForm p (x + x') y = jForm p x y + jForm p x' y := by sorry
