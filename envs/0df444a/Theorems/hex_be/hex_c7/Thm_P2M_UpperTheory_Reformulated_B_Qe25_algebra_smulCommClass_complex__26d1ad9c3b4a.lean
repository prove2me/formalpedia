-- Prove2me | Theorems.hex_be.hex_c7.Thm_P2M_UpperTheory_Reformulated_B_Qe25_algebra_smulCommClass_complex__26d1ad9c3b4a
-- name    : P2M_UpperTheory_Reformulated_B_Qe25_algebra_smulCommClass_complex__26d1ad9c3b4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:57.118128+00:00
-- url     : https://prove2.me/theorems/bec7c0f5-613e-5dd1-a7ea-92429d7f3994
-- title:
--   P2 M Upper Theory Reformulated B Qe25 algebra smul Comm Class complex  26d1ad9c3b4a: P2 M Upper Theory Reformulated B Qe25 algebra smul Comm Class complex  26d1ad9c3b4a
-- statement:
--   The P2 M Upper Theory Reformulated B Qe25 algebra smul Comm Class complex  26d1ad9c3b4a construction uses the P2 M Upper Theory Reformulated B Qe25 algebra smul Comm Class complex  26d1ad9c3b4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L67-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L67-L78

import Mathlib
import Definitions.hex_6d.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraSmulCommClassComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qe25_algebra_smulCommClass_complex__26d1ad9c3b4a.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E] {f g : (Fin m → ℂ) → E},
      f ∈
          {f : (Fin m → ℂ) → E |
            ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
        g ∈
            {f : (Fin m → ℂ) → E |
              ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (UpperTheory.Reformulated.B.Qe25.OmX m) ∧ ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, f x = (0 : E)} →
          ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f + g) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
            ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (f + g) x = (0 : E) := by sorry

alias «UpperTheory».«Reformulated».«B».«Qe25».«algebra_smulCommClass_complex».«» := P2M_UpperTheory_Reformulated_B_Qe25_algebra_smulCommClass_complex__26d1ad9c3b4a
