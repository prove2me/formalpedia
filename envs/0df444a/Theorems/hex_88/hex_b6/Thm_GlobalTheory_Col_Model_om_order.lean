-- Prove2me | Theorems.hex_88.hex_b6.Thm_GlobalTheory_Col_Model_om_order
-- name    : GlobalTheory.Col.Model.om_order
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:38:21.662807+00:00
-- url     : https://prove2.me/theorems/88b6bbeb-52ad-43ad-983b-ae642a639b68
-- title:
--   Model: om order
-- statement:
--   The Model construction uses the om order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L40-L49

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

theorem GlobalTheory.Col.Model.om_order (hu : (p : R) ∈ nonunits R) :
    ((om p : PowerSeries R).map (Ideal.Quotient.mk (Ideal.span {(p : R)}))).order.toNat = p := by sorry
