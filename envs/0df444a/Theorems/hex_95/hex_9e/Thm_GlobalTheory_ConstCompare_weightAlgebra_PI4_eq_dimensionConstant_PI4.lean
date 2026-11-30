-- Prove2me | Theorems.hex_95.hex_9e.Thm_GlobalTheory_ConstCompare_weightAlgebra_PI4_eq_dimensionConstant_PI4
-- name    : GlobalTheory.ConstCompare.weightAlgebra_PI4_eq_dimensionConstant_PI4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:34:42.505135+00:00
-- url     : https://prove2.me/theorems/959efc3b-90f3-5464-b9ae-ca6973ee5e88
-- title:
--   Const Compare: weight Algebra PI4 eq dimension Constant PI4
-- statement:
--   The Const Compare construction uses the weight Algebra PI4 eq dimension Constant PI4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L70-L72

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

theorem GlobalTheory.ConstCompare.weightAlgebra_PI4_eq_dimensionConstant_PI4 (D : D7) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (PLam lNc : ℝ) :
    WeightAlgebra.PI4 D j PLam lNc = DimensionConstantBounds.PI4 D PLam lNc := by sorry
