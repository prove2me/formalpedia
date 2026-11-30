-- Prove2me | Theorems.hex_71.hex_b0.Thm_GlobalTheory_ConstCompare_domAt_iff
-- name    : GlobalTheory.ConstCompare.domAt_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:34:10.039284+00:00
-- url     : https://prove2.me/theorems/71b0c22c-ce12-5271-a356-9895bd281d4f
-- title:
--   Const Compare: dom At iff
-- statement:
--   The Const Compare construction uses the dom At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L107-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L107-L126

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

theorem GlobalTheory.ConstCompare.domAt_iff (L : SizeData₂ D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (nW : ℕ) (CP : ℝ) :
    WeightAlgebra.DomAt D L j nW CP ↔
      (10 ^ 3 ≤ CP ∧ (1 * CP) ^ 20 ≤ DimensionConstantBounds.Z L ∧
        DimensionConstantBounds.PU D ≤ DimensionConstantBounds.grade L CP 1 ∧ DimensionConstantBounds.LamStar D ≤ DimensionConstantBounds.grade L CP 1 ∧
        DimensionConstantBounds.PN L ≤ DimensionConstantBounds.grade L CP 1 ∧ DimensionConstantBounds.PO L ≤ DimensionConstantBounds.grade L CP 2 ∧
        (DimensionConstantBounds.n0 D j : ℝ) ≤ DimensionConstantBounds.grade L CP 3 ∧ DimensionConstantBounds.sizeConstantAtWeight D nW ≤ DimensionConstantBounds.grade L CP 4 ∧
        DimensionConstantBounds.DivisibilityWeightConstant D ≤ DimensionConstantBounds.grade L CP 10) := by sorry
