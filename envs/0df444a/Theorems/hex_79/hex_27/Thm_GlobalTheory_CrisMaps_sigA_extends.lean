-- Prove2me | Theorems.hex_79.hex_27.Thm_GlobalTheory_CrisMaps_sigA_extends
-- name    : GlobalTheory.CrisMaps.sigA_extends
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:32:17.972489+00:00
-- url     : https://prove2.me/theorems/7927047b-c0a8-5f49-af30-f2e3fb656ec4
-- title:
--   Cris Maps: sig A extends
-- statement:
--   The Cris Maps construction uses the sig A extends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L20-L21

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

theorem GlobalTheory.CrisMaps.sigA_extends (g : Per.Gq l) : Extends (Per.σA g) (sigA g) := by sorry
