-- Prove2me | Theorems.hex_63.hex_59.Thm_NRR_EMP_max_normalized_weight_nonneg
-- name    : NRR.EMP.max_normalized_weight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:08.486413+00:00
-- url     : https://prove2.me/theorems/63598e89-f7f1-5b08-87f1-5bd6fa6b3913
-- title:
--   EMP: max normalized weight nonneg
-- statement:
--   The EMP construction uses the max normalized weight nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L282-L299
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L282-L299

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
open Geometry RealInnerProductSpace
variable {n : Nat}

theorem NRR.EMP.max_normalized_weight_nonneg
    (hn : 0 < n) (w : Fin n → Real)
    (k : Fin n) (hk : ∀ i, w i ≤ w k)
    (hw : WeightNormalized w) :
    0 ≤ w k := by sorry
