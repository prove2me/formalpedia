-- Prove2me | Theorems.hex_ac.hex_57.Thm_GlobalTheory_SqTop_Model_Qn_ne_zero
-- name    : GlobalTheory.SqTop.Model.Qn_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:22:19.285266+00:00
-- url     : https://prove2.me/theorems/ac57b1c7-f025-58a8-acb5-f4d80cb95511
-- title:
--   Model: Qn ne zero
-- statement:
--   The Model construction uses the Qn ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L93-L94

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {Lc : LevCh D T} {sc : GlobalTheory.ChiGrid.Consts} (G : GridData Lc sc) {μ₀ : T}

theorem GlobalTheory.SqTop.Model.Qn_ne_zero (t : T) : Qn G t ≠ 0 := by sorry
