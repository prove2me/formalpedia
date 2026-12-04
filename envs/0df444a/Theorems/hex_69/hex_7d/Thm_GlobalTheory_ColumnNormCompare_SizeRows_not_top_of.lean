-- Prove2me | Theorems.hex_69.hex_7d.Thm_GlobalTheory_ColumnNormCompare_SizeRows_not_top_of
-- name    : GlobalTheory.ColumnNormCompare.SizeRows.not_top_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:18:41.294936+00:00
-- url     : https://prove2.me/theorems/697d59f7-8b01-5b0e-b504-2d51bc76eeba
-- title:
--   Size Rows: not top of
-- statement:
--   The Size Rows construction uses the not top of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L60-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLeLOfLeCond.lean#L60-L73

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

theorem GlobalTheory.ColumnNormCompare.SizeRows.not_top_of (z : RPl D.R) (hz : ¬ PlaceLogThetaBounds.IsTopPl (numDatumOfParameters D large₂) z) :
    (D.eTau (tauPl D z) : D.R.GG) ∉ D.host.topPlaces := by sorry
