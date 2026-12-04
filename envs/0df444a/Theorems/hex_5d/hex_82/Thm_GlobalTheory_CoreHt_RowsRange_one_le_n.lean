-- Prove2me | Theorems.hex_5d.hex_82.Thm_GlobalTheory_CoreHt_RowsRange_one_le_n
-- name    : GlobalTheory.CoreHt.RowsRange.one_le_n
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:54:47.91884+00:00
-- url     : https://prove2.me/theorems/5d82bfd7-bc9a-594c-8fa7-bd2c60f3ee69
-- title:
--   Rows Range: one le n
-- statement:
--   The Rows Range construction uses the one le n property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NuRowZeroLeThreeMul.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NuRowZeroLeThreeMul.lean#L24-L26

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

theorem GlobalTheory.CoreHt.RowsRange.one_le_n (D : D7) : (1 : ℝ) ≤ D.R.n := by sorry
