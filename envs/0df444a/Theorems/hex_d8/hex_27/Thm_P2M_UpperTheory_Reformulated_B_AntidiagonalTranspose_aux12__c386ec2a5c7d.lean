-- Prove2me | Theorems.hex_d8.hex_27.Thm_P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux12__c386ec2a5c7d
-- name    : P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux12__c386ec2a5c7d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:10.403619+00:00
-- url     : https://prove2.me/theorems/d8275c6c-4019-5588-9af9-e6e1b2ac8dbc
-- title:
--   P2 M Upper Theory Reformulated B Antidiagonal Transpose aux12  c386ec2a5c7d: P2 M Upper Theory Reformulated B Antidiagonal Transpose aux12  c386ec2a5c7d
-- statement:
--   The P2 M Upper Theory Reformulated B Antidiagonal Transpose aux12  c386ec2a5c7d construction uses the P2 M Upper Theory Reformulated B Antidiagonal Transpose aux12  c386ec2a5c7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L131-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L131-L141

import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux12__c386ec2a5c7d.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.AntidiagonalTranspose.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«AntidiagonalTranspose».«aux12».«» := P2M_UpperTheory_Reformulated_B_AntidiagonalTranspose_aux12__c386ec2a5c7d
