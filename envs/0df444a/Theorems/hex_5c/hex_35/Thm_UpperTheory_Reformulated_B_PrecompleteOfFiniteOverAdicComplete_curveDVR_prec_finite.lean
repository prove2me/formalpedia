-- Prove2me | Theorems.hex_5c.hex_35.Thm_UpperTheory_Reformulated_B_PrecompleteOfFiniteOverAdicComplete_curveDVR_prec_finite
-- name    : UpperTheory.Reformulated.B.PrecompleteOfFiniteOverAdicComplete.curveDVR_prec_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:33.866569+00:00
-- url     : https://prove2.me/theorems/5c35c0aa-e7ac-56c9-8bea-440d9bbdb57c
-- title:
--   Precomplete Of Finite Over Adic Complete: curve DVR prec finite
-- statement:
--   The Precomplete Of Finite Over Adic Complete construction uses the curve DVR prec finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CurveDVRPrecompleteFinite.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CurveDVRPrecompleteFinite.lean#L3-L21

import Mathlib
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CurveDVRPrecompleteFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.PrecompleteOfFiniteOverAdicComplete.curveDVR_prec_finite :
    ∀ {O M : Type} [inst : CommRing O] [IsNoetherianRing O]
    (I : Ideal O) [IsAdicComplete I O] [inst_3 : AddCommGroup M] [inst_4 : _root_.Module O M] [Module.Finite O M],
    IsPrecomplete I M := by sorry
