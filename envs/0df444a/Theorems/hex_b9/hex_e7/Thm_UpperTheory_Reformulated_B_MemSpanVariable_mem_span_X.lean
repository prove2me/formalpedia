-- Prove2me | Theorems.hex_b9.hex_e7.Thm_UpperTheory_Reformulated_B_MemSpanVariable_mem_span_X
-- name    : UpperTheory.Reformulated.B.MemSpanVariable.mem_span_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:26.353766+00:00
-- url     : https://prove2.me/theorems/b9e7507b-dd61-4aeb-af2f-8be70c07c337
-- title:
--   Mem Span Variable: mem span X
-- statement:
--   The Mem Span Variable construction uses the mem span X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemSpanVariable.lean#L3-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MemSpanVariable.lean#L3-L52

import Mathlib
import Definitions.hex_cd.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemSpanVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.MemSpanVariable.mem_span_X :
    ∀ {O σ : Type} [inst : CommRing O] [Fintype σ]
    (f : MvPowerSeries σ O),
    (MvPowerSeries.constantCoeff : MvPowerSeries σ O → O) f = (0 : O) → f ∈ Ideal.span (Set.range MvPowerSeries.X) := by sorry
