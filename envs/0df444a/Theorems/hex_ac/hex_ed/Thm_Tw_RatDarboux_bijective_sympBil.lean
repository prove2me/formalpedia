-- Prove2me | Theorems.hex_ac.hex_ed.Thm_Tw_RatDarboux_bijective_sympBil
-- name    : Tw.RatDarboux.bijective_sympBil
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:33.342185+00:00
-- url     : https://prove2.me/theorems/aced0c09-a326-5120-8ce8-bb8837584dd2
-- title:
--   Rat Darboux: bijective symp Bil
-- statement:
--   The Rat Darboux construction uses the bijective symp Bil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsRationalDarbouxHermitianTensorAdeles.lean#L83-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/ExistsRationalDarbouxHermitianTensorAdeles.lean#L83-L114

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_95.hex_bb.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsRationalDarbouxHermitianTensorAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Tw Tw.RatDarboux
open _root_.GlobalTheory
open scoped TensorProduct
open Matrix Module GlobalTheory.WeilM
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem Tw.RatDarboux.bijective_sympBil [CharZero F] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) {JA : Matrix α α E}
    {JB : Matrix β β E} (hA : JA.det ≠ 0) (hB : JB.det ≠ 0) : Function.Bijective (sympBil σ (-1) JA JB) := by sorry
