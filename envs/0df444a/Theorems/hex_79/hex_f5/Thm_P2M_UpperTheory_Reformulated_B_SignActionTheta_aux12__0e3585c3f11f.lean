-- Prove2me | Theorems.hex_79.hex_f5.Thm_P2M_UpperTheory_Reformulated_B_SignActionTheta_aux12__0e3585c3f11f
-- name    : P2M_UpperTheory_Reformulated_B_SignActionTheta_aux12__0e3585c3f11f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:49.580562+00:00
-- url     : https://prove2.me/theorems/79f52910-e780-5ef2-aee3-f95b1146a96b
-- title:
--   P2 M Upper Theory Reformulated B Sign Action Theta aux12  0e3585c3f11f: P2 M Upper Theory Reformulated B Sign Action Theta aux12  0e3585c3f11f
-- statement:
--   The P2 M Upper Theory Reformulated B Sign Action Theta aux12  0e3585c3f11f construction uses the P2 M Upper Theory Reformulated B Sign Action Theta aux12  0e3585c3f11f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L101-L114

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_SignActionTheta_aux12__0e3585c3f11f.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.SignActionTheta.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.SignActionTheta.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.SignActionTheta.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«SignActionTheta».«aux12».«» := P2M_UpperTheory_Reformulated_B_SignActionTheta_aux12__0e3585c3f11f
