-- Prove2me | Theorems.hex_b0.hex_ac.Thm_UpperTheory_Reformulated_B_Qh18_rootb
-- name    : UpperTheory.Reformulated.B.Qh18.rootb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:44.25265+00:00
-- url     : https://prove2.me/theorems/b0ac55a1-a5f5-5fed-a4ba-54bd57017181
-- title:
--   Qh18: rootb
-- statement:
--   The Qh18 construction uses the rootb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnitBallSubring.lean#L20-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnitBallSubring.lean#L20-L41

import Mathlib
import Definitions.hex_8e.hex_30.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnitBallSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh18.rootb :
    ∀ {K : Type} [inst : NormedField K] [IsUltrametricDist K] (l m : ℕ),
    Nat.Prime l → l ≠ (2 : ℕ) → ∀ (z : K), z ^ l ^ m = (1 : K) → ‖z - (1 : K)‖ ^ l ^ m ≤ ‖(↑l : K)‖ := by sorry
