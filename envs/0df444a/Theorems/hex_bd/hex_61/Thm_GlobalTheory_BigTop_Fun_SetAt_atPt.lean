-- Prove2me | Theorems.hex_bd.hex_61.Thm_GlobalTheory_BigTop_Fun_SetAt_atPt
-- name    : GlobalTheory.BigTop.Fun.SetAt.atPt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:42:13.432182+00:00
-- url     : https://prove2.me/theorems/bd61b5e1-7ed3-5556-b5ad-c268e31a175f
-- title:
--   Set At: at Pt
-- statement:
--   The Set At construction uses the at Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/SizeAt.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/SizeAt.lean#L23-L30

import Mathlib
import Definitions.hex_c6.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoicesAlt
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigTop.Fun.SetAt.atPt (h : SetAt) {Q : ChP} (hQ : Big Q) : AtPt Q := by sorry
