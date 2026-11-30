-- Prove2me | Theorems.hex_d3.hex_ac.Thm_UpperTheory_Reformulated_B_SetIntegralDifferentiability_contDiff_setIntegral_nat
-- name    : UpperTheory.Reformulated.B.SetIntegralDifferentiability.contDiff_setIntegral_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:08:17.520347+00:00
-- url     : https://prove2.me/theorems/d3ac597b-928e-4a0f-b8ce-88385e8db85f
-- title:
--   Set Integral Differentiability: cont Diff set Integral nat
-- statement:
--   The Set Integral Differentiability construction uses the cont Diff set Integral nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SetIntegralDifferentiability.lean#L39-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SetIntegralDifferentiability.lean#L39-L64

import Mathlib
import Definitions.hex_0c.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SetIntegralDifferentiability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.Reformulated.B.SetIntegralDifferentiability.contDiff_setIntegral_nat :
    ∀ {X P E : Type} [inst : TopologicalSpace X] [T2Space X]
    [inst_2 : MeasurableSpace X] [BorelSpace X] [inst_4 : NormedAddCommGroup P] [inst_5 : NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [inst_7 : NormedAddCommGroup E] [inst_8 : NormedSpace ℝ E] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasureOnCompacts μ] {K : Set X},
    IsCompact K →
      ∀ {a : X → E},
        Continuous a →
          ∀ (m : ℕ) {F : Type} [inst : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [CompleteSpace F]
            (Ψ : P × E → F),
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ →
              ContDiff ℝ (↑m : WithTop ℕ∞) fun (p : P) ↦ ∫ (x : X) in K, Ψ (p, a x) ∂μ := by sorry
