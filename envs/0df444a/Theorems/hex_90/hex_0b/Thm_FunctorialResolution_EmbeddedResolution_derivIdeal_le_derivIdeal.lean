-- Prove2me | Theorems.hex_90.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_derivIdeal_le_derivIdeal
-- name    : FunctorialResolution.EmbeddedResolution.derivIdeal_le_derivIdeal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T10:46:37.403378+00:00
-- url     : https://prove2.me/theorems/900b948b-755b-40d8-9936-25388421bc3a
-- title:
--   Embedded Resolution: deriv Ideal le deriv Ideal
-- statement:
--   The Embedded Resolution construction uses the deriv Ideal le deriv Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/DerivativeIdeal.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/DerivativeIdeal.lean#L56-L58

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution

theorem FunctorialResolution.EmbeddedResolution.derivIdeal_le_derivIdeal (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : derivIdeal k I ≤ derivIdeal k J := by sorry
