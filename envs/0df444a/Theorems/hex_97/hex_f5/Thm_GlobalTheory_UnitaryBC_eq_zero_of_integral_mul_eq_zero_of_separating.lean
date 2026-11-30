-- Prove2me | Theorems.hex_97.hex_f5.Thm_GlobalTheory_UnitaryBC_eq_zero_of_integral_mul_eq_zero_of_separating
-- name    : GlobalTheory.UnitaryBC.eq_zero_of_integral_mul_eq_zero_of_separating
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:10.55802+00:00
-- url     : https://prove2.me/theorems/97f5f907-d801-56ca-9ec5-ee9d2bed3092
-- title:
--   Unitary BC: eq zero of integral mul eq zero of separating
-- statement:
--   The Unitary BC construction uses the eq zero of integral mul eq zero of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslates.lean#L38-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslates.lean#L38-L78

import Mathlib
import Definitions.hex_71.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinitePointsDetect
import Definitions.hex_4f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnitaryBC

theorem GlobalTheory.UnitaryBC.eq_zero_of_integral_mul_eq_zero_of_separating {K : Type} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (R : Subalgebra ℂ (K → ℂ))
    (hc : ∀ p ∈ R, Continuous p) (hs : ∀ p ∈ R, star p ∈ R)
    (hsep : ∀ x y : K, x ≠ y → ∃ p ∈ R, p x ≠ p y) (g : K → ℂ) (hg : Continuous g)
    (h0 : ∀ p ∈ R, ∫ k, g k * p k ∂μ = 0) : g = 0 := by sorry
