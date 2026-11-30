-- Prove2me | Theorems.hex_c5.hex_3d.Thm_FunctorialResolution_EmbeddedResolution_map_logDerivIdealIterate_ker_le_derivIdealIterate_map
-- name    : FunctorialResolution.EmbeddedResolution.map_logDerivIdealIterate_ker_le_derivIdealIterate_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T10:48:13.060798+00:00
-- url     : https://prove2.me/theorems/c53d2670-c2c8-403e-b018-863abf990fc8
-- title:
--   Embedded Resolution: map log Deriv Ideal Iterate ker le deriv Ideal Iterate map
-- statement:
--   The Embedded Resolution construction uses the map log Deriv Ideal Iterate ker le deriv Ideal Iterate map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdealQuotient.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdealQuotient.lean#L30-L38

import Mathlib
import Definitions.hex_f1.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdeal
import Definitions.hex_05.hex_42.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdeal
import Definitions.hex_e1.hex_4e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivationOfSurjective
import Definitions.hex_9b.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
variable (k : Type*) [CommRing k] {S T : Type*} [CommRing S] [CommRing T]
  [Algebra k S] [Algebra k T]

theorem FunctorialResolution.EmbeddedResolution.map_logDerivIdealIterate_ker_le_derivIdealIterate_map (f : S →ₐ[k] T)
    (hf : Function.Surjective f) (r : ℕ) (J : Ideal S) :
    Ideal.map f.toRingHom (logDerivIdealIterate k (RingHom.ker f.toRingHom) r J)
      ≤ derivIdealIterate k r (Ideal.map f.toRingHom J) := by sorry
