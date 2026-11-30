-- Prove2me | Theorems.hex_d6.hex_3d.Thm_NRR_EMP_positiveWeightMass_le_card_mul_max
-- name    : NRR.EMP.positiveWeightMass_le_card_mul_max
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:36.594312+00:00
-- url     : https://prove2.me/theorems/d63d0671-7440-5a93-a065-62b57b9a282f
-- title:
--   EMP: positive Weight Mass le card mul max
-- statement:
--   The EMP construction uses the positive Weight Mass le card mul max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L301-L314
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L301-L314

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

theorem NRR.EMP.positiveWeightMass_le_card_mul_max
    (hn : 0 < n) (w : Fin n → Real)
    (k : Fin n) (hk : ∀ i, w i ≤ w k)
    (hw : WeightNormalized w) :
    positiveWeightMass w ≤ (n : Real) * w k := by sorry
