-- Prove2me | Theorems.hex_92.hex_22.Thm_GlobalTheory_CoreHt_RowsRangeS_one_le_scL
-- name    : GlobalTheory.CoreHt.RowsRangeS.one_le_scL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:45:10.994497+00:00
-- url     : https://prove2.me/theorems/92224c56-fb87-5159-9d4b-6a68d69614a2
-- title:
--   Rows Range S: one le sc L
-- statement:
--   The Rows Range S construction uses the one le sc L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIcc.lean#L14-L15

import Mathlib
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt GlobalTheory.CoreHt.RowsRangeS
variable {D : D7}
variable {D : D7}

theorem GlobalTheory.CoreHt.RowsRangeS.one_le_scL (L : SizeData₂ D) : 1 ≤ L.sc.L := by sorry
