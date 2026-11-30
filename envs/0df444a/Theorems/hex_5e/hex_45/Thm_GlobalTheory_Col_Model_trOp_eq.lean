-- Prove2me | Theorems.hex_5e.hex_45.Thm_GlobalTheory_Col_Model_trOp_eq
-- name    : GlobalTheory.Col.Model.trOp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:46:56.572514+00:00
-- url     : https://prove2.me/theorems/5e455685-a516-5de7-b3bf-3fff1d25f062
-- title:
--   Model: tr Op eq
-- statement:
--   The Model construction uses the tr Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L325-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L325-L325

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
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.Col.Model.trOp_eq (h : PowerSeries R) : trOp p h = Algebra.trace (PowerSeries R) (Up R p) h := by sorry
