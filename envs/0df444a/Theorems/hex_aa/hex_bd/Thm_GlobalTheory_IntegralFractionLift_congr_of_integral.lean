-- Prove2me | Theorems.hex_aa.hex_bd.Thm_GlobalTheory_IntegralFractionLift_congr_of_integral
-- name    : GlobalTheory.IntegralFractionLift.congr_of_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:07:08.782501+00:00
-- url     : https://prove2.me/theorems/aabdac66-6e9b-5de3-9482-c3f54ba69bfd
-- title:
--   Integral Fraction Lift: congr of integral
-- statement:
--   The Integral Fraction Lift construction uses the congr of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L116-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L116-L131

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_3c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory GlobalTheory.IntegralFractionLift
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (V : ValuationSubring Ω)

theorem GlobalTheory.IntegralFractionLift.congr_of_integral [Algebra.IsAlgebraic L Ω] (s : Ω →+* Ω)
    (h : ∀ b : Ω, IsIntegral (below L V) b → V.valuation (s b - b) < 1) {x : Ω} (hx : x ∈ V) :
    V.valuation (s x - x) < 1 := by sorry
