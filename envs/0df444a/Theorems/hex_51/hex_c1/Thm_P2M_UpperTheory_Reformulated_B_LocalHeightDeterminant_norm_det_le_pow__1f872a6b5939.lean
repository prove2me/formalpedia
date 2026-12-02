-- Prove2me | Theorems.hex_51.hex_c1.Thm_P2M_UpperTheory_Reformulated_B_LocalHeightDeterminant_norm_det_le_pow__1f872a6b5939
-- name    : P2M_UpperTheory_Reformulated_B_LocalHeightDeterminant_norm_det_le_pow__1f872a6b5939
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:41.45304+00:00
-- url     : https://prove2.me/theorems/51c185d8-633e-510e-95b1-2c01b729f464
-- title:
--   P2 M Upper Theory Reformulated B Local Height Determinant norm det le pow  1f872a6b5939: P2 M Upper Theory Reformulated B Local Height Determinant norm det le pow  1f872a6b5939
-- statement:
--   The P2 M Upper Theory Reformulated B Local Height Determinant norm det le pow  1f872a6b5939 construction uses the P2 M Upper Theory Reformulated B Local Height Determinant norm det le pow  1f872a6b5939 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocalHeightDeterminant.lean#L11-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LocalHeightDeterminant.lean#L11-L34

import Mathlib
import Definitions.hex_31.hex_cf.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocalHeightDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_LocalHeightDeterminant_norm_det_le_pow__1f872a6b5939.{u_1} :
    ∀ {R : Type u_1} [inst : NormedField R] [IsUltrametricDist R] {n : ℕ} (g : GL (Fin n) R),
      ‖(↑g : Matrix (Fin n) (Fin n) R).det‖ ≤ UpperTheory.Reformulated.B.LocalHeightDeterminant.locHeight g ^ n := by sorry

alias «UpperTheory».«Reformulated».«B».«LocalHeightDeterminant».«norm_det_le_pow».«» := P2M_UpperTheory_Reformulated_B_LocalHeightDeterminant_norm_det_le_pow__1f872a6b5939
