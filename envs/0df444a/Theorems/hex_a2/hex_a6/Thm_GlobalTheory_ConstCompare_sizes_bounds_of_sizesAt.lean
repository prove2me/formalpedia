-- Prove2me | Theorems.hex_a2.hex_a6.Thm_GlobalTheory_ConstCompare_sizes_bounds_of_sizesAt
-- name    : GlobalTheory.ConstCompare.sizes_bounds_of_sizesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:34:46.869452+00:00
-- url     : https://prove2.me/theorems/a2a65bee-549d-5945-a190-b47c1f961f7d
-- title:
--   Const Compare: sizes bounds of sizes At
-- statement:
--   The Const Compare construction uses the sizes bounds of sizes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L216-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L216-L258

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

theorem GlobalTheory.ConstCompare.sizes_bounds_of_sizesAt (L : SizeData₂ D) (h : SizesAt L) :
    L.sc.x ^ 2 ≤ (D.R.f : ℝ) * (D.R.r : ℝ) ∧
      logdE D / (2 * (D.R.f : ℝ)) + |L.logDerivativeAtOne| ≤ 2 * L.sc.L ∧ |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps := by sorry
