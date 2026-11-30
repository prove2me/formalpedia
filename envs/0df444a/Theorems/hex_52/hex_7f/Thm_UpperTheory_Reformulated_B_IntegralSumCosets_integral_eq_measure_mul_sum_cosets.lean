-- Prove2me | Theorems.hex_52.hex_7f.Thm_UpperTheory_Reformulated_B_IntegralSumCosets_integral_eq_measure_mul_sum_cosets
-- name    : UpperTheory.Reformulated.B.IntegralSumCosets.integral_eq_measure_mul_sum_cosets
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:30.10905+00:00
-- url     : https://prove2.me/theorems/527f7a9d-9422-4b23-b65e-c93838119b01
-- title:
--   Integral Sum Cosets: integral eq measure mul sum cosets
-- statement:
--   The Integral Sum Cosets construction uses the integral eq measure mul sum cosets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralSumCosets.lean#L3-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IntegralSumCosets.lean#L3-L69

import Mathlib
import Definitions.hex_29.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralSumCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IntegralSumCosets.integral_eq_measure_mul_sum_cosets :
    ∀ (G : Type) [inst : Group G] [inst_1 : TopologicalSpace G]
    [IsTopologicalGroup G] [inst_3 : MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G)
    [μ.IsMulRightInvariant] [MeasureTheory.IsFiniteMeasureOnCompacts μ] (K : Subgroup G),
    IsOpen (↑K : Set G) →
      IsCompact (↑K : Set G) →
        ∀ (ι : Type) (R : ι → G) (S : Finset ι) (f : G → ℂ),
          (∀ (a b : ι), R a * (R b)⁻¹ ∈ K → a = b) →
            (∀ κ ∈ K, ∀ (g : G), f (κ * g) = f g) →
              (∀ (g : G), f g ≠ (0 : ℂ) → ∃ a ∈ S, g * (R a)⁻¹ ∈ K) →
                ∫ (g : G), f g ∂μ = (↑(μ.real (↑K : Set G)) : ℂ) * ∑ a ∈ S, f (R a) := by sorry
