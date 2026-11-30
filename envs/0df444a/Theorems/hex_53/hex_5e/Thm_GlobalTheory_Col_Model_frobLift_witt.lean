-- Prove2me | Theorems.hex_53.hex_5e.Thm_GlobalTheory_Col_Model_frobLift_witt
-- name    : GlobalTheory.Col.Model.frobLift_witt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:37:56.47294+00:00
-- url     : https://prove2.me/theorems/535e081e-39a6-5476-875d-395b36ff5b32
-- title:
--   Model: frob Lift witt
-- statement:
--   The Model construction uses the frob Lift witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L9-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L9-L29

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col

theorem GlobalTheory.Col.Model.frobLift_witt (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    FrobLift (WittVector p k) p (WittVector.frobeniusEquiv p k) := by sorry
