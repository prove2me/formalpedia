-- Prove2me | Theorems.hex_5e.hex_ca.Thm_UpperTheory_Reformulated_B_ExistsColumnVector_ex_col
-- name    : UpperTheory.Reformulated.B.ExistsColumnVector.ex_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:34.410328+00:00
-- url     : https://prove2.me/theorems/5eca07ef-4b17-45c7-9d4d-7a8ab3e2e629
-- title:
--   Exists Column Vector: ex col
-- statement:
--   The Exists Column Vector construction uses the ex col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsColumnVector.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsColumnVector.lean#L3-L22

import Mathlib
import Definitions.hex_ca.hex_50.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsColumnVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.ExistsColumnVector.ex_col :
    ∀ {k : Type} [inst : Field k] {n : ℕ} (v : Fin (n + (1 : ℕ)) → k),
    v ≠ (0 : Fin (n + (1 : ℕ)) → k) →
      ∃ (q : GL (Fin (n + (1 : ℕ))) k),
        (↑q : Matrix (Fin (n + (1 : ℕ))) (Fin (n + (1 : ℕ))) k).mulVec (Pi.single (0 : Fin (n + (1 : ℕ))) (1 : k)) =
          v := by sorry
