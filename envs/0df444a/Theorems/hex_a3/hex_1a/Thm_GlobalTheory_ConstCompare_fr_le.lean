-- Prove2me | Theorems.hex_a3.hex_1a.Thm_GlobalTheory_ConstCompare_fr_le
-- name    : GlobalTheory.ConstCompare.fr_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:24:39.317939+00:00
-- url     : https://prove2.me/theorems/a31ac878-f6be-5aec-97ac-7d0e5a5ac3ae
-- title:
--   Const Compare: fr le
-- statement:
--   The Const Compare construction uses the fr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L192-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L192-L207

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

theorem GlobalTheory.ConstCompare.fr_le (L : SizeData₂ D) {C : ℝ} (hC : 2 * L.Ct ≤ C) : (D.R.f : ℝ) * D.R.r ≤ L.sc.x ^ C := by sorry
