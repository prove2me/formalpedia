-- Prove2me | Theorems.hex_7e.hex_87.Thm_P2M_UpperTheory_Reformulated_B_Qe25_zero_contDiffOn_supported__dbffb4fd25ab
-- name    : P2M_UpperTheory_Reformulated_B_Qe25_zero_contDiffOn_supported__dbffb4fd25ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:33.74775+00:00
-- url     : https://prove2.me/theorems/7e870973-3868-5d82-8c3b-dc9954fb182b
-- title:
--   P2 M Upper Theory Reformulated B Qe25 zero cont Diff On supported  dbffb4fd25ab: P2 M Upper Theory Reformulated B Qe25 zero cont Diff On supported  dbffb4fd25ab
-- statement:
--   The P2 M Upper Theory Reformulated B Qe25 zero cont Diff On supported  dbffb4fd25ab construction uses the P2 M Upper Theory Reformulated B Qe25 zero cont Diff On supported  dbffb4fd25ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraSmulCommClassComplex.lean#L80-L85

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

theorem P2M_UpperTheory_Reformulated_B_Qe25_zero_contDiffOn_supported__dbffb4fd25ab.{u_1} :
    ∀ (m : ℕ) (E : Type u_1) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E],
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (0 : (Fin m → ℂ) → E) (UpperTheory.Reformulated.B.Qe25.OmX m) ∧
        ∀ x ∉ UpperTheory.Reformulated.B.Qe25.OmX m, (0 : (Fin m → ℂ) → E) x = (0 : E) := by sorry

alias «UpperTheory».«Reformulated».«B».«Qe25».«zero_contDiffOn_supported».«» := P2M_UpperTheory_Reformulated_B_Qe25_zero_contDiffOn_supported__dbffb4fd25ab
