-- Prove2me | Theorems.hex_54.hex_fd.Thm_GlobalTheory_ConjModulus_conjB_mul
-- name    : GlobalTheory.ConjModulus.conjB_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:22.460182+00:00
-- url     : https://prove2.me/theorems/54fd5556-44e2-50cf-9646-2ab5277d161f
-- title:
--   Conj Modulus: conj B mul
-- statement:
--   The Conj Modulus construction uses the conj B mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulRightEqOfFundamentalDomain.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapMulRightEqOfFundamentalDomain.lean#L51-L54

import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_2a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulRightEqOfFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.ConjModulus

theorem GlobalTheory.ConjModulus.conjB_mul {H G : Type} [Group H] [Group G] (ι : H →* G) (B : Subgroup G)
    (hB : ∀ x : H, ∀ b ∈ B, ι x * b * (ι x)⁻¹ ∈ B) (x y : H) :
    conjB ι B hB (x * y) = conjB ι B hB x ∘ conjB ι B hB y := by sorry
