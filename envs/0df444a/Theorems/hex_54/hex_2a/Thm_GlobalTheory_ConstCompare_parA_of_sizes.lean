-- Prove2me | Theorems.hex_54.hex_2a.Thm_GlobalTheory_ConstCompare_parA_of_sizes
-- name    : GlobalTheory.ConstCompare.parA_of_sizes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:19.155459+00:00
-- url     : https://prove2.me/theorems/542adf33-8bfd-5ce4-ac78-672d7ac010b1
-- title:
--   Const Compare: par A of sizes
-- statement:
--   The Const Compare construction uses the par A of sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L209-L214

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

theorem GlobalTheory.ConstCompare.parA_of_sizes (L : SizeData₂ D) {C CA : ℝ} (h : DimensionConstantBounds.Sizes L C) (hL : |L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps)
    (h1 : C ≤ CA) (h2 : 2 * L.Ct ≤ CA) : WeightAlgebra.ParA L CA := by sorry
