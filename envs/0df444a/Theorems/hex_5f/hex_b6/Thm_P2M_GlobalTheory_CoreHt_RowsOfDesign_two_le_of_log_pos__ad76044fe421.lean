-- Prove2me | Theorems.hex_5f.hex_b6.Thm_P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_of_log_pos__ad76044fe421
-- name    : P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_of_log_pos__ad76044fe421
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:44.716439+00:00
-- url     : https://prove2.me/theorems/5fb6339a-fe51-51dd-9caa-ffbdaa460b1d
-- title:
--   P2 M Global Theory Core Ht Rows Of Design two le of log pos  ad76044fe421: P2 M Global Theory Core Ht Rows Of Design two le of log pos  ad76044fe421
-- statement:
--   The P2 M Global Theory Core Ht Rows Of Design two le of log pos  ad76044fe421 construction uses the P2 M Global Theory Core Ht Rows Of Design two le of log pos  ad76044fe421 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwoLeOfLogPos.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwoLeOfLogPos.lean#L10-L13

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_34.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwoLeOfLogPos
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
open GlobalTheory GlobalTheory.CoreHt GlobalTheory.CoreHt.RowsOfDesign

theorem P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_of_log_pos__ad76044fe421 (n : ℕ) (h : 0 < Real.log (n : ℝ)) : 2 ≤ n := by sorry

alias «GlobalTheory».«CoreHt».«RowsOfDesign».«two_le_of_log_pos'» := P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_of_log_pos__ad76044fe421
