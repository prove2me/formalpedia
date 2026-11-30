-- Prove2me | Theorems.hex_67.hex_c4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_dimBound_le_dimBoundMax
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.dimBound_le_dimBoundMax
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:42:40.347291+00:00
-- url     : https://prove2.me/theorems/67c4063f-79d8-56fe-9f10-591479cb1223
-- title:
--   Dimension Constant Bounds: dim Bound le dim Bound Max
-- statement:
--   The Dimension Constant Bounds construction uses the dim Bound le dim Bound Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L174-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/DimensionConstantBounds.lean#L174-L177

import Mathlib
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds
open Formalism.BasicNotions Formalism.MainNotions.WeightFamilies NumberField

theorem GlobalTheory.IndefiniteRowSideFullHecke.DimensionConstantBounds.dimBound_le_dimBoundMax (D : D7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) : n0 D j ≤ dimBoundMax D := by sorry
