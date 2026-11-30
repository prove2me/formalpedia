-- Prove2me | Theorems.hex_4f.hex_30.Thm_ReciprocityTheory_GeometryOfNumbersTheory_wma_sum_log_le
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.wma_sum_log_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:29.532783+00:00
-- url     : https://prove2.me/theorems/4f3070c5-c522-41dd-9421-acb13240da57
-- title:
--   Geometry Of Numbers Theory: wma sum log le
-- statement:
--   The Geometry Of Numbers Theory construction uses the wma sum log le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/MatrixArithmetic/WeakMatSt.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/MatrixArithmetic/WeakMatSt.lean#L5-L25

import Mathlib
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory

theorem ReciprocityTheory.GeometryOfNumbersTheory.wma_sum_log_le {ι : Type} [Fintype ι] [Nonempty ι] (t : ι → ℝ) (ht : ∀ σ, 0 ≤ t σ) :
    ∑ σ, Real.log (1 + t σ) ≤
      Fintype.card ι * Real.log (1 + (∑ σ, t σ) / Fintype.card ι) := by sorry
