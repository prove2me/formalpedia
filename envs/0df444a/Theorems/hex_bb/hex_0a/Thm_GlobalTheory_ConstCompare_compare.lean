-- Prove2me | Theorems.hex_bb.hex_0a.Thm_GlobalTheory_ConstCompare_compare
-- name    : GlobalTheory.ConstCompare.compare
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:15.914155+00:00
-- url     : https://prove2.me/theorems/bb0a338a-842a-56a8-b2b6-a7fd4672d879
-- title:
--   Const Compare: compare
-- statement:
--   The Const Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L269-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L269-L288

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}

theorem GlobalTheory.ConstCompare.compare {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) (X : WeightFamilies.Prov D) :
    (WeightAlgebra.qq D = DimensionConstantBounds.q D ∧ WeightAlgebra.g0 D = DimensionConstantBounds.g0 D ∧
      (∀ (j : ℕ) (CP : ℝ) (w : WeightFamilies.Wt D j), WeightAlgebra.cc D L CP 12 7 w = DimensionConstantBounds.c L CP (DimensionConstantBounds.degF w)) ∧
      WeightAlgebra.lamStar D = DimensionConstantBounds.LamStar D ∧ WeightAlgebra.PN D L = DimensionConstantBounds.PN L ∧ (∀ j, WeightAlgebra.n0 D j = DimensionConstantBounds.n0 D j) ∧
      WeightAlgebra.Zb D L = DimensionConstantBounds.Z L ∧ WeightAlgebra.lrd D = DimensionConstantBounds.lrd D ∧ WeightAlgebra.PU D = DimensionConstantBounds.PU D ∧ WeightAlgebra.PO D L = DimensionConstantBounds.PO L ∧
      (∀ nW, WeightAlgebra.sizeConstantAtParamsWeight D nW = DimensionConstantBounds.sizeConstantAtWeight D nW) ∧ WeightAlgebra.sizeConstantAtParamsWeight D T.nWn = DimensionConstantBounds.sizeConstantAtParamsWeight T ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DivisibilityWeightConstant D j = DimensionConstantBounds.DivisibilityWeightConstant D) ∧
      (∀ j, 1 ≤ j → j ≤ D.R.m → ∀ PLam lNc, WeightAlgebra.PI4 D j PLam lNc = DimensionConstantBounds.PI4 D PLam lNc) ∧
      (∀ PLam po, WeightAlgebra.Gc L X PLam po = DimensionConstantBounds.G L X PLam po)) ∧
    (∀ CP, (∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DomAt D L j T.nWn CP) ↔ DimensionConstantBounds.Dom T CP) ∧
    (WeightAlgebra.OPO L X ↔ DimensionConstantBounds.RingBound L X) ∧
    (∀ C, (WeightAlgebra.ParA L C ∧ RowsSecond L) ↔ (DimensionConstantBounds.Sizes L C ∧ RowsFirst L C)) ∧
    (∀ CP C, ((∀ j, 1 ≤ j → j ≤ D.R.m → WeightAlgebra.DomAt D L j T.nWn CP) ∧ WeightAlgebra.OPO L X ∧ WeightAlgebra.ParA L C ∧ RowsSecond L) ↔
      (DimensionConstantBounds.Hyp T X CP C ∧ RowsFirst L C)) := by sorry
