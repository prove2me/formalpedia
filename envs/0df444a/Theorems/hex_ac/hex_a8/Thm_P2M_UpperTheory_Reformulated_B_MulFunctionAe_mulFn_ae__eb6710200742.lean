-- Prove2me | Theorems.hex_ac.hex_a8.Thm_P2M_UpperTheory_Reformulated_B_MulFunctionAe_mulFn_ae__eb6710200742
-- name    : P2M_UpperTheory_Reformulated_B_MulFunctionAe_mulFn_ae__eb6710200742
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:15.186156+00:00
-- url     : https://prove2.me/theorems/aca8cac5-5c33-574d-91b4-66b066ee39a8
-- title:
--   P2 M Upper Theory Reformulated B Mul Function Ae mul Fn ae  eb6710200742: P2 M Upper Theory Reformulated B Mul Function Ae mul Fn ae  eb6710200742
-- statement:
--   The P2 M Upper Theory Reformulated B Mul Function Ae mul Fn ae  eb6710200742 construction uses the P2 M Upper Theory Reformulated B Mul Function Ae mul Fn ae  eb6710200742 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulFunctionAe.lean#L4-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulFunctionAe.lean#L4-L11

import Mathlib
import Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
import Definitions.hex_88.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulFunctionAe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_MulFunctionAe_mulFn_ae__eb6710200742.{u_1} :
    ∀ {X : Type u_1} [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ) (hc : Measurable c)
      (hb : ∀ (x : X), |c x| ≤ (1 : ℝ)) (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
      (↑(↑(UpperTheory.Reformulated.B.MultiplicationFunction.mulFn c hc hb f) : X →ₘ[ν] ℂ) : X → ℂ) =ᵐ[ν] fun (x : X) ↦
        (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x := by sorry

alias «UpperTheory».«Reformulated».«B».«MulFunctionAe».«mulFn_ae».«» := P2M_UpperTheory_Reformulated_B_MulFunctionAe_mulFn_ae__eb6710200742
