-- Prove2me | Theorems.hex_5c.hex_09.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealIterate_iSup_le
-- name    : FunctorialResolution.EmbeddedResolution.logDerivIdealIterate_iSup_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T10:47:51.760065+00:00
-- url     : https://prove2.me/theorems/5c09157c-b0a3-451e-b8cd-85c3d59e2702
-- title:
--   Embedded Resolution: log Deriv Ideal Iterate i Sup le
-- statement:
--   The Embedded Resolution construction uses the log Deriv Ideal Iterate i Sup le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdeal.lean#L167-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/DerivativeIdeal/LogDerivativeIdeal.lean#L167-L175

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

theorem FunctorialResolution.EmbeddedResolution.logDerivIdealIterate_iSup_le {ι : Sort*} (P : Ideal S) (r : ℕ) (J : ι → Ideal S) :
    logDerivIdealIterate k P r (⨆ i, J i) ≤ ⨆ i, logDerivIdealIterate k P r (J i) := by sorry
