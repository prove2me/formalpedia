-- Prove2me | Theorems.hex_90.hex_38.Thm_GlobalTheory_CrisMaps_phiA_extends
-- name    : GlobalTheory.CrisMaps.phiA_extends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:32:17.744843+00:00
-- url     : https://prove2.me/theorems/90385edc-76ec-5d0d-954f-dfe102c84206
-- title:
--   Cris Maps: phi A extends
-- statement:
--   The Cris Maps construction uses the phi A extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L17-L18

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CrisMaps.phiA_extends (l : ℕ) [Fact l.Prime] : Extends (Per.φA l) (phiA l) := by sorry
