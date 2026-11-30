-- Prove2me | Theorems.hex_9a.hex_53.Thm_UpperTheory_Reformulated_B_AlgebraicPointIntegral_algpt_int
-- name    : UpperTheory.Reformulated.B.AlgebraicPointIntegral.algpt_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:23.559747+00:00
-- url     : https://prove2.me/theorems/9a538010-ce2e-405f-a9ff-0d3cd3f83db0
-- title:
--   Algebraic Point Integral: algpt int
-- statement:
--   The Algebraic Point Integral construction uses the algpt int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraicPointIntegral.lean#L40-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AlgebraicPointIntegral.lean#L40-L74

import Mathlib
import Definitions.hex_1c.hex_e5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlgebraicPointIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.Reformulated.B.AlgebraicPointIntegral.algpt_int :
    ∀ {O : Type} [inst : CommRing O] [inst_1 : IsDomain O]
    [inst_2 : IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {R : Type} [inst_4 : CommRing R]
    [inst_5 : Algebra O R] [inst_6 : IsLocalRing R] {K : Type} [inst_7 : Field K] [inst_8 : Algebra O K]
    [FaithfulSMul O K] [Algebra.IsAlgebraic O K] (f : R →ₐ[O] K),
    ∀ a ∈ IsLocalRing.maximalIdeal R, IsIntegral O ((f : R → K) a) := by sorry
