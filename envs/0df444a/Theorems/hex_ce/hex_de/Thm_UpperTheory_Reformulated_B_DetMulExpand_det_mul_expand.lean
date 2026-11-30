-- Prove2me | Theorems.hex_ce.hex_de.Thm_UpperTheory_Reformulated_B_DetMulExpand_det_mul_expand
-- name    : UpperTheory.Reformulated.B.DetMulExpand.det_mul_expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:24:01.966503+00:00
-- url     : https://prove2.me/theorems/cede2574-e0f9-4fc4-8bc2-bfdc1981c7c9
-- title:
--   Det Mul Expand: det mul expand
-- statement:
--   The Det Mul Expand construction uses the det mul expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DetMulExpand.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DetMulExpand.lean#L3-L18

import Mathlib
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.DetMulExpand.det_mul_expand :
    ∀ {F : Type} [inst : CommRing F] {k r : ℕ} (A : Matrix (Fin k) (Fin r) F) (B : Matrix (Fin r) (Fin k) F),
      (A * B).det = ∑ f : Fin k → Fin r, (∏ a : Fin k, A a (f a)) * (B.submatrix f id).det := by sorry
