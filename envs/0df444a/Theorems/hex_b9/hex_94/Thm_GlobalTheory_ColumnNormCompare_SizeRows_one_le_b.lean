-- Prove2me | Theorems.hex_b9.hex_94.Thm_GlobalTheory_ColumnNormCompare_SizeRows_one_le_b
-- name    : GlobalTheory.ColumnNormCompare.SizeRows.one_le_b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:19:07.236603+00:00
-- url     : https://prove2.me/theorems/b9941208-7fa5-5e79-8977-d40893dfdb8f
-- title:
--   Size Rows: one le b
-- statement:
--   The Size Rows construction uses the one le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L12-L15

import Mathlib
import Definitions.hex_e9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassFam
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recWts recSeam recGlob Twist)
open GlobalTheory GlobalTheory.ColumnNormCompare GlobalTheory.ColumnNormCompare.SizeRows
variable {D : D7} {large₂ : SizeData₂ D}

theorem GlobalTheory.ColumnNormCompare.SizeRows.one_le_b (s : Scale) : 1 ≤ s.b := by sorry
