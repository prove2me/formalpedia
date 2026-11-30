-- Prove2me | Theorems.hex_d4.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_mem_tangentDerivations_span_singleton
-- name    : FunctorialResolution.EmbeddedResolution.mem_tangentDerivations_span_singleton
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:15:19.142979+00:00
-- url     : https://prove2.me/theorems/d49e6463-1164-462e-b256-1dd2493d8ab2
-- title:
--   Embedded Resolution: mem tangent Derivations span singleton
-- statement:
--   The Embedded Resolution construction uses the mem tangent Derivations span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdeal.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdeal.lean#L32-L44

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

theorem FunctorialResolution.EmbeddedResolution.mem_tangentDerivations_span_singleton (x : S) (D : Derivation k S S) :
    D ∈ tangentDerivations k (Ideal.span ({x} : Set S)) ↔
      D x ∈ Ideal.span ({x} : Set S) := by sorry
