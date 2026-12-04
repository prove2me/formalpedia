-- Prove2me | Theorems.hex_c5.hex_46.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_reversedIndex_injective
-- name    : FunctorialResolution.EmbeddedResolution.MonomialCenter.reversedIndex_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:10:43.782638+00:00
-- url     : https://prove2.me/theorems/c546fd1f-f2e1-5ba4-8dc4-54344fd630cc
-- title:
--   Monomial Center: reversed Index injective
-- statement:
--   The Monomial Center construction uses the reversed Index injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L75-L80

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_f8.hex_b0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_MonomialPrincipalization
import Definitions.hex_3e.hex_b5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_CenterInvariant
import Definitions.hex_cb.hex_32.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_LexOrderEncoding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MonomialCenter

theorem FunctorialResolution.EmbeddedResolution.MonomialCenter.reversedIndex_injective {n : ℕ} : Function.Injective (reversedIndex n) := by sorry
