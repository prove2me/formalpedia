-- Prove2me | Theorems.hex_72.hex_0c.Thm_GlobalTheory_CrisMaps_phiA_sigA
-- name    : GlobalTheory.CrisMaps.phiA_sigA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:32:04.671153+00:00
-- url     : https://prove2.me/theorems/720cf477-cc67-5485-ad6d-3910112ba8cb
-- title:
--   Cris Maps: phi A sig A
-- statement:
--   The Cris Maps construction uses the phi A sig A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L23-L24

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

theorem GlobalTheory.CrisMaps.phiA_sigA (g : Per.Gq l) (x : Per.Acris l) : phiA l (sigA g x) = sigA g (phiA l x) := by sorry
