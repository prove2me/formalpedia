-- Prove2me | Theorems.hex_9a.hex_b4.Thm_P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_rdE__07dbf39cb77a
-- name    : P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_rdE__07dbf39cb77a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:55:56.857407+00:00
-- url     : https://prove2.me/theorems/9ab4ba11-91d1-5fed-a06a-74b106360abe
-- title:
--   P2 M Global Theory Core Ht Rows Of Design two le rd E  07dbf39cb77a: P2 M Global Theory Core Ht Rows Of Design two le rd E  07dbf39cb77a
-- statement:
--   The P2 M Global Theory Core Ht Rows Of Design two le rd E  07dbf39cb77a construction uses the P2 M Global Theory Core Ht Rows Of Design two le rd E  07dbf39cb77a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwoLeOfLogPos.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwoLeOfLogPos.lean#L15-L22

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_34.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwoLeOfLogPos
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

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

theorem P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_rdE__07dbf39cb77a (D : D7) (hq : 2 ≤ D.host.q) (hd : 2 ≤ D.host.d) : 2 ≤ D.host.rdE := by sorry

alias «GlobalTheory».«CoreHt».«RowsOfDesign».«two_le_rdE'» := P2M_GlobalTheory_CoreHt_RowsOfDesign_two_le_rdE__07dbf39cb77a
