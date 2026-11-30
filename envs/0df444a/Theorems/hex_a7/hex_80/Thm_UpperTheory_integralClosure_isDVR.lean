-- Prove2me | Theorems.hex_a7.hex_80.Thm_UpperTheory_integralClosure_isDVR
-- name    : UpperTheory.integralClosure_isDVR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:31:58.942459+00:00
-- url     : https://prove2.me/theorems/a78089fc-e6bb-4386-a478-30b33409c764
-- title:
--   Upper Theory: integral Closure is DVR
-- statement:
--   The Upper Theory construction uses the integral Closure is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsDiscreteValuationRingIntegralClosure.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsDiscreteValuationRingIntegralClosure.lean#L63-L66

import Mathlib
import Definitions.hex_26.hex_92.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsDiscreteValuationRingIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial

theorem UpperTheory.integralClosure_isDVR :
    ∀ {l : ℕ} [Fact (Nat.Prime l)] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] ↥K], IsDiscreteValuationRing ↥(integralClosure ℤ_[l] ↥K) := by sorry
