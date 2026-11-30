-- Prove2me | Theorems.hex_d8.hex_5f.Thm_GlobalTheory_quotientIntegral_oneDoubleCoset_eq_mul_value
-- name    : GlobalTheory.quotientIntegral_oneDoubleCoset_eq_mul_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:16:31.962127+00:00
-- url     : https://prove2.me/theorems/d85f0562-1be2-554f-9343-9d5cda0f2fb7
-- title:
--   Global Theory: quotient Integral one Double Coset eq mul value
-- statement:
--   The Global Theory construction uses the quotient Integral one Double Coset eq mul value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuotientIntegralOneDoubleCosetEqMulValue.lean#L7-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/QuotientIntegralOneDoubleCosetEqMulValue.lean#L7-L77

import Mathlib
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_0a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_QuotientIntegralOneDoubleCosetEqMulValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Grow
open GlobalTheory

theorem GlobalTheory.quotientIntegral_oneDoubleCoset_eq_mul_value (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (R K : Subgroup G)
    (hR : IsClosed (R : Set G)) (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
    (ρ : Measure R) (μ : Measure G) (hρ : ρ.IsHaarMeasure) (hρr : ρ.IsMulRightInvariant) (hμ : μ.IsHaarMeasure)
    (t : G) : ∃ w : ℂ, w ≠ 0 ∧ ∀ f : G → ℂ, (∀ r ∈ R, ∀ g, f (r * g) = f g) → (∀ k ∈ K, ∀ g, f (g * k) = f g) →
      (∀ g, f g ≠ 0 → ∃ r ∈ R, ∃ k ∈ K, g = r * t * k) → IsQuotIntL1 ρ μ f (w * f t) := by sorry
