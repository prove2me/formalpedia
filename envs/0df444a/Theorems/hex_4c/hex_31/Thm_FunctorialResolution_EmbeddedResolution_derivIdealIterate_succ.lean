-- Prove2me | Theorems.hex_4c.hex_31.Thm_FunctorialResolution_EmbeddedResolution_derivIdealIterate_succ
-- name    : FunctorialResolution.EmbeddedResolution.derivIdealIterate_succ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:01:39.85675+00:00
-- url     : https://prove2.me/theorems/4c31314a-7c6c-4ebe-a035-c97be28397ea
-- title:
--   Embedded Resolution: deriv Ideal Iterate succ
-- statement:
--   The Embedded Resolution construction uses the deriv Ideal Iterate succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/DerivativeIdeal.lean#L225-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/DerivativeIdeal.lean#L225-L227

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

theorem FunctorialResolution.EmbeddedResolution.derivIdealIterate_succ (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    derivIdealIterate k (r + 1) J = derivIdeal k (derivIdealIterate k r J) := by sorry
