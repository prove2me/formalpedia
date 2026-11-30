-- Prove2me | Theorems.hex_ad.hex_4f.Thm_GlobalTheory_Col_Model_frobLift_ops
-- name    : GlobalTheory.Col.Model.frobLift_ops
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:46:00.74192+00:00
-- url     : https://prove2.me/theorems/ad4f433b-2b69-4f77-a657-6c0d2e8bb54c
-- title:
--   Model: frob Lift ops
-- statement:
--   The Model construction uses the frob Lift ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L349-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L349-L352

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

theorem GlobalTheory.Col.Model.frobLift_ops {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R) (F : FrobLift R p σ)
    (g : PowerSeries R) : normOp p (phi p hp.out.pos g) = g ^ p ∧ trOp p (phi p hp.out.pos g) = p • g := by sorry
