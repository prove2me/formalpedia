-- Prove2me | Theorems.hex_51.hex_25.Thm_GlobalTheory_Fc_RL_PrimAt_row
-- name    : GlobalTheory.Fc.RL.PrimAt.row
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:12:39.087485+00:00
-- url     : https://prove2.me/theorems/512583b6-7c1a-5b2d-8b92-68dadaf34c02
-- title:
--   Prim At: row
-- statement:
--   The Prim At construction uses the row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParameters.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EntryHPAAtParameters.lean#L17-L21

import Mathlib
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_e5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParameters
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.RL GlobalTheory.Fc.RL.PrimAt
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL}

theorem GlobalTheory.Fc.RL.PrimAt.row (p : Prm hL) (Q : V4.Slot) : R1.PeriodAdmissibilityAtBundlePoints Q (IsLinked p) := by sorry
