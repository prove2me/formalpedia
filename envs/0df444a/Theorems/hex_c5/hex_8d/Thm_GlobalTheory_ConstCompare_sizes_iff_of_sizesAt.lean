-- Prove2me | Theorems.hex_c5.hex_8d.Thm_GlobalTheory_ConstCompare_sizes_iff_of_sizesAt
-- name    : GlobalTheory.ConstCompare.sizes_iff_of_sizesAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:20:14.776708+00:00
-- url     : https://prove2.me/theorems/c58d184a-4d4c-5b68-93e1-9b9f2c97624c
-- title:
--   Const Compare: sizes iff of sizes At
-- statement:
--   The Const Compare construction uses the sizes iff of sizes At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L260-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L260-L267

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem GlobalTheory.ConstCompare.sizes_iff_of_sizesAt (L : SizeData₂ D) (h : SizesAt L) {C : ℝ} (hC : 2 * L.Ct ≤ C) :
    (WeightAlgebra.ParA L C ∧ (2 * (D.R.f : ℝ) * (D.R.m : ℝ)) ^ 4 ≤ D.host.rdE ^ 3) ↔ DimensionConstantBounds.Sizes L C := by sorry
