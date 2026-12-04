-- Prove2me | Theorems.hex_9d.hex_95.Thm_GlobalTheory_IntegralFractionLift_exists_correction
-- name    : GlobalTheory.IntegralFractionLift.exists_correction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:07:07.48731+00:00
-- url     : https://prove2.me/theorems/9d95b6ee-4b8d-5d4e-a417-e5daba671401
-- title:
--   Integral Fraction Lift: exists correction
-- statement:
--   The Integral Fraction Lift construction uses the exists correction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L155-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfForall.lean#L155-L242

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

theorem GlobalTheory.IntegralFractionLift.exists_correction [IsGalois L Ω] (s : Ω ≃+* Ω) (t : L ≃+* L)
    (hst : ∀ y, s (algebraMap L Ω y) = algebraMap L Ω (t y))
    (ht : ∀ y, t y ∈ below L V ↔ y ∈ below L V)
    (ht1 : ∀ y ∈ below L V, V.valuation (algebraMap L Ω (t y - y)) < 1) :
    ∃ g : Ω ≃ₐ[L] Ω, ∀ b : Ω, IsIntegral (below L V) b → V.valuation (g (s b) - b) < 1 := by sorry
