-- Prove2me | Theorems.hex_5e.hex_4c.Thm_GlobalTheory_ConstCompare_row_rd
-- name    : GlobalTheory.ConstCompare.row_rd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:34:43.981044+00:00
-- url     : https://prove2.me/theorems/5e4cd0a4-ebf2-5e81-91e1-ec8577f5f92b
-- title:
--   Const Compare: row rd
-- statement:
--   The Const Compare construction uses the row rd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L159-L166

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

theorem GlobalTheory.ConstCompare.row_rd (D : D7) (h : (2 * (D.R.f : ℝ) * (D.R.m : ℝ)) ^ 4 ≤ D.host.rdE ^ 3) :
    2 * (D.R.f : ℝ) * D.R.m ≤ D.host.rdE := by sorry
