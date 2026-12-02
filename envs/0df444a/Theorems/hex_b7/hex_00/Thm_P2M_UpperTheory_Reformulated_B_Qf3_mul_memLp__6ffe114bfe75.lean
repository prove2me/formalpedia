-- Prove2me | Theorems.hex_b7.hex_00.Thm_P2M_UpperTheory_Reformulated_B_Qf3_mul_memLp__6ffe114bfe75
-- name    : P2M_UpperTheory_Reformulated_B_Qf3_mul_memLp__6ffe114bfe75
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:45.643651+00:00
-- url     : https://prove2.me/theorems/b7003dba-3023-5f3e-a09d-c87b3feb2646
-- title:
--   P2 M Upper Theory Reformulated B Qf3 mul mem Lp  6ffe114bfe75: P2 M Upper Theory Reformulated B Qf3 mul mem Lp  6ffe114bfe75
-- statement:
--   The P2 M Upper Theory Reformulated B Qf3 mul mem Lp  6ffe114bfe75 construction uses the P2 M Upper Theory Reformulated B Qf3 mul mem Lp  6ffe114bfe75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulMemLp.lean#L3-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MulMemLp.lean#L3-L16

import Mathlib
import Definitions.hex_63.hex_e5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemLp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qf3_mul_memLp__6ffe114bfe75.{u_1} :
    ∀ {X : Type u_1}
    [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ),
    Measurable c →
      (∀ (x : X), |c x| ≤ (1 : ℝ)) →
        ∀ (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
          MeasureTheory.MemLp (fun (x : X) ↦ (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x) (2 : ENNReal) ν := by sorry

alias «UpperTheory».«Reformulated».«B».«Qf3».«mul_memLp».«» := P2M_UpperTheory_Reformulated_B_Qf3_mul_memLp__6ffe114bfe75
