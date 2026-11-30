-- Prove2me | Theorems.hex_81.hex_41.Thm_GlobalTheory_ConstCompare_flipOneTwo_eq_sizeConstantAtWeight
-- name    : GlobalTheory.ConstCompare.flipOneTwo_eq_sizeConstantAtWeight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:24:38.033624+00:00
-- url     : https://prove2.me/theorems/81411cd0-f996-5416-8e95-8f3254089db2
-- title:
--   Const Compare: flip One Two eq size Constant At Weight
-- statement:
--   The Const Compare construction uses the flip One Two eq size Constant At Weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L62-L65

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

theorem GlobalTheory.ConstCompare.flipOneTwo_eq_sizeConstantAtWeight (D : D7) (nW : ℕ) : WeightAlgebra.sizeConstantAtParamsWeight D nW = DimensionConstantBounds.sizeConstantAtWeight D nW := by sorry
