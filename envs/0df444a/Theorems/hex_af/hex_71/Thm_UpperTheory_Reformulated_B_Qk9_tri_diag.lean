-- Prove2me | Theorems.hex_af.hex_71.Thm_UpperTheory_Reformulated_B_Qk9_tri_diag
-- name    : UpperTheory.Reformulated.B.Qk9.tri_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:51.288979+00:00
-- url     : https://prove2.me/theorems/af71a277-58c3-45c1-9ede-063211a5ce8c
-- title:
--   Qk9: tri diag
-- statement:
--   The Qk9 construction uses the tri diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TriDiag.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/TriDiag.lean#L3-L15

import Mathlib
import Definitions.hex_28.hex_5a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TriDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk9.tri_diag :
    ∀ {R : Type} [inst : CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R),
    A.BlockTriangular id → B.BlockTriangular id → ∀ (i : Fin n), (A * B) i i = A i i * B i i := by sorry
