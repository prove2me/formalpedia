-- Prove2me | Theorems.hex_7d.hex_2e.Thm_UpperTheory_Reformulated_B_Qk4_aeval_mul_homog
-- name    : UpperTheory.Reformulated.B.Qk4.aeval_mul_homog
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:48.460765+00:00
-- url     : https://prove2.me/theorems/7d2e4787-f111-517c-b984-52717ff5f592
-- title:
--   Qk4: aeval mul homog
-- statement:
--   The Qk4 construction uses the aeval mul homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalMulHomog.lean#L3-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalMulHomog.lean#L3-L19

import Mathlib
import Definitions.hex_45.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMulHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk4.aeval_mul_homog :
    ∀ {n : ℕ} {A G S : Type} [inst : CommRing A]
    [inst_1 : CommRing S] [inst_2 : Algebra A S] {P : MvPolynomial G A},
    P.IsHomogeneous n →
      ∀ (b : S) (x : G → S),
        (MvPolynomial.aeval fun (g : G) ↦ b * x g : MvPolynomial G A → S) P =
          b ^ n * (MvPolynomial.aeval x : MvPolynomial G A → S) P := by sorry
