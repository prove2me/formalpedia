-- Prove2me | Theorems.hex_a0.hex_e5.Thm_GlobalTheory_HTPair_isInv_bot
-- name    : GlobalTheory.HTPair.isInv_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:01:51.018471+00:00
-- url     : https://prove2.me/theorems/a0e5a662-a332-40bb-beb4-7cce948519d1
-- title:
--   HTPair: is Inv bot
-- statement:
--   The HTPair construction uses the is Inv bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L52-L54

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective

theorem GlobalTheory.HTPair.isInv_bot {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A] (a : A) :
    IsInv (⊥ : Subgroup (WithConv (A →ₐ[O] O))) a := by sorry
