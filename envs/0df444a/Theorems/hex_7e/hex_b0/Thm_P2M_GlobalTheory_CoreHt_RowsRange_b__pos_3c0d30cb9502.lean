-- Prove2me | Theorems.hex_7e.hex_b0.Thm_P2M_GlobalTheory_CoreHt_RowsRange_b__pos_3c0d30cb9502
-- name    : P2M_GlobalTheory_CoreHt_RowsRange_b__pos_3c0d30cb9502
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:52:25.591808+00:00
-- url     : https://prove2.me/theorems/7eb00558-2421-5798-b65b-bd03f869589a
-- title:
--   P2 M Global Theory Core Ht Rows Range b  pos 3c0d30cb9502: P2 M Global Theory Core Ht Rows Range b  pos 3c0d30cb9502
-- statement:
--   The P2 M Global Theory Core Ht Rows Range b  pos 3c0d30cb9502 construction uses the P2 M Global Theory Core Ht Rows Range b  pos 3c0d30cb9502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NuRowZeroLeThreeMul.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NuRowZeroLeThreeMul.lean#L18-L22

import Mathlib
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightWith
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_75.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NuRowZeroLeThreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare
attribute [local instance] GlobalTheory.Mem.Col2.starE
open GlobalTheory GlobalTheory.CoreHt GlobalTheory.CoreHt.RowsRange
variable {D : D7}

theorem P2M_GlobalTheory_CoreHt_RowsRange_b__pos_3c0d30cb9502 (L : SizeData₂ D) : 0 < L.sc.b' := by sorry

alias «GlobalTheory».«CoreHt».«RowsRange».«b'_pos» := P2M_GlobalTheory_CoreHt_RowsRange_b__pos_3c0d30cb9502
