-- Prove2me | Theorems.hex_71.hex_f5.Thm_UpperTheory_Reformulated_B_Ra1_ab_eval
-- name    : UpperTheory.Reformulated.B.Ra1.ab_eval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:50.520725+00:00
-- url     : https://prove2.me/theorems/71f55d23-fd58-4888-8404-7a09da6724d4
-- title:
--   Ra1: ab eval
-- statement:
--   The Ra1 construction uses the ab eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AbEval.lean#L3-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AbEval.lean#L3-L41

import Mathlib
import Definitions.hex_2e.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AbEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ra1.ab_eval :
    ∀ {k X : Type} [inst : Field k] [Inhabited X] (r : ℕ)
    (H : Submodule k (X → k)),
    Module.Finite k ↥H →
      Module.finrank k ↥H ≤ r → ∃ (t : Fin r → X), ∀ φ ∈ H, (∀ (a : Fin r), φ (t a) = (0 : k)) → φ = (0 : X → k) := by sorry
