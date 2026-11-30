-- Prove2me | Theorems.hex_5b.hex_dc.Thm_UpperTheory_Reformulated_B_BlockFourMatrices_main
-- name    : UpperTheory.Reformulated.B.BlockFourMatrices.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:13.889689+00:00
-- url     : https://prove2.me/theorems/5bdc748c-9557-5fd5-840f-97aa34c80314
-- title:
--   Block Four Matrices: main
-- statement:
--   The Block Four Matrices construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BlockFourMatrices.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/BlockFourMatrices.lean#L13-L18

import Mathlib
import Definitions.hex_e8.hex_36.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockFourMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.BlockFourMatrices.main :
    ∀ {R S : Type} {m : ℕ} (f : R → S) (a b c d : Matrix (Fin m) (Fin m) R),
      (UpperTheory.Reformulated.B.BlockFourMatrices.blk4 a b c d).map f = UpperTheory.Reformulated.B.BlockFourMatrices.blk4 (a.map f) (b.map f) (c.map f) (d.map f) := by sorry
