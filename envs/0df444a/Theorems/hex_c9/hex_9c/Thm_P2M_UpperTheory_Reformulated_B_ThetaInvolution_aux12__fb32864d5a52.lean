-- Prove2me | Theorems.hex_c9.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux12__fb32864d5a52
-- name    : P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux12__fb32864d5a52
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:28:18.719156+00:00
-- url     : https://prove2.me/theorems/c99ca2d0-65f7-5436-8e33-605235eadf0b
-- title:
--   P2 M Upper Theory Reformulated B Theta Involution aux12  fb32864d5a52: P2 M Upper Theory Reformulated B Theta Involution aux12  fb32864d5a52
-- statement:
--   The P2 M Upper Theory Reformulated B Theta Involution aux12  fb32864d5a52 construction uses the P2 M Upper Theory Reformulated B Theta Involution aux12  fb32864d5a52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ThetaInvolution.lean#L116-L127

import Mathlib
import Definitions.hex_b3.hex_d3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ThetaInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux12__fb32864d5a52.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ThetaInvolution.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«ThetaInvolution».«aux12».«» := P2M_UpperTheory_Reformulated_B_ThetaInvolution_aux12__fb32864d5a52
