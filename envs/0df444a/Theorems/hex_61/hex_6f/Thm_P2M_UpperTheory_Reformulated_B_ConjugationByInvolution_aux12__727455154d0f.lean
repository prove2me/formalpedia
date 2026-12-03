-- Prove2me | Theorems.hex_61.hex_6f.Thm_P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux12__727455154d0f
-- name    : P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux12__727455154d0f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T21:27:44.374739+00:00
-- url     : https://prove2.me/theorems/616fe444-eeb1-5e1d-8372-9fd67a8df524
-- title:
--   P2 M Upper Theory Reformulated B Conjugation By Involution aux12  727455154d0f: P2 M Upper Theory Reformulated B Conjugation By Involution aux12  727455154d0f
-- statement:
--   The P2 M Upper Theory Reformulated B Conjugation By Involution aux12  727455154d0f construction uses the P2 M Upper Theory Reformulated B Conjugation By Involution aux12  727455154d0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjugationByInvolution.lean#L103-L113

import Mathlib
import Definitions.hex_60.hex_04.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjugationByInvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux12__727455154d0f.{u_1} :
    ∀ (m : ℕ) (R : Type u_1) [inst : CommRing R] (s t : ℤˣ),
      (if s * t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ConjugationByInvolution.thetaAut m R) =
        (if s = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ConjugationByInvolution.thetaAut m R) *
          if t = (1 : ℤˣ) then (1 : MulAut (GL (Fin m) R)) else UpperTheory.Reformulated.B.ConjugationByInvolution.thetaAut m R := by sorry

alias «UpperTheory».«Reformulated».«B».«ConjugationByInvolution».«aux12».«» := P2M_UpperTheory_Reformulated_B_ConjugationByInvolution_aux12__727455154d0f
