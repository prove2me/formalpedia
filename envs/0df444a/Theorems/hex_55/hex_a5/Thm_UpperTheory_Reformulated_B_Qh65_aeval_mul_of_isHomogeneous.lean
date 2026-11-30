-- Prove2me | Theorems.hex_55.hex_a5.Thm_UpperTheory_Reformulated_B_Qh65_aeval_mul_of_isHomogeneous
-- name    : UpperTheory.Reformulated.B.Qh65.aeval_mul_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:51.524667+00:00
-- url     : https://prove2.me/theorems/55a5fc46-3412-4eb9-a560-b8f9d4b0a233
-- title:
--   Qh65: aeval mul of is Homogeneous
-- statement:
--   The Qh65 construction uses the aeval mul of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalMulOfIsHomogeneous.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalMulOfIsHomogeneous.lean#L3-L21

import Mathlib
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMulOfIsHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh65.aeval_mul_of_isHomogeneous :
    ∀ {σ R : Type} [Fintype σ]
    [inst : CommRing R] [inst_1 : Algebra ℚ R] {P : MvPolynomial σ ℚ} {d : ℕ},
    P.IsHomogeneous d →
      ∀ (y : R) (g : σ → R),
        (MvPolynomial.aeval fun (k : σ) ↦ y * g k : MvPolynomial σ ℚ → R) P =
          y ^ d * (MvPolynomial.aeval g : MvPolynomial σ ℚ → R) P := by sorry
