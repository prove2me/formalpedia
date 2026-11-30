-- Prove2me | Theorems.hex_c4.hex_98.Thm_UpperTheory_Reformulated_B_PointFinitePower_ptFin_pow
-- name    : UpperTheory.Reformulated.B.PointFinitePower.ptFin_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:28.492468+00:00
-- url     : https://prove2.me/theorems/c4984c94-3206-5e51-9d68-7531248abfe9
-- title:
--   Point Finite Power: pt Fin pow
-- statement:
--   The Point Finite Power construction uses the pt Fin pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PointFinitePower.lean#L3-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PointFinitePower.lean#L3-L53

import Mathlib
import Definitions.hex_d1.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PointFinitePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PointFinitePower.ptFin_pow :
    ∀ {O S : Type} [inst : CommRing O] [inst_1 : CommRing S]
    [inst_2 : Algebra O S] [IsNoetherianRing S] (m : Ideal S),
    (∀ (x : S), ∃ (a : O), x - (Algebra.algebraMap O S : O → S) a ∈ m) →
      ∀ (n : ℕ), ∃ (N : Submodule O S), N.FG ∧ ∀ (x : S), ∃ y ∈ N, x - y ∈ m ^ n := by sorry
