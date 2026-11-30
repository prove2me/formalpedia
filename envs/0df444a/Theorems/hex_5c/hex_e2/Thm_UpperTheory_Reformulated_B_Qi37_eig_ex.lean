-- Prove2me | Theorems.hex_5c.hex_e2.Thm_UpperTheory_Reformulated_B_Qi37_eig_ex
-- name    : UpperTheory.Reformulated.B.Qi37.eig_ex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:45.741208+00:00
-- url     : https://prove2.me/theorems/5ce21b00-58c6-54c0-adc3-16d22b64ef5b
-- title:
--   Qi37: eig ex
-- statement:
--   The Qi37 construction uses the eig ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EigEx.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EigEx.lean#L3-L18

import Mathlib
import Definitions.hex_2e.hex_67.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EigEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qi37.eig_ex :
    ∀ {k : Type} [inst : Field k] {n : ℕ} (P : Matrix (Fin n) (Fin n) k)
    (a : Fin n → k),
    P.charpoly = ∏ i : Fin n, (Polynomial.X - (Polynomial.C : k → Polynomial k) (a i)) →
      ∀ (i : Fin n), ∃ (v : Fin n → k), v ≠ (0 : Fin n → k) ∧ P.mulVec v = a i • v := by sorry
