-- Prove2me | Theorems.hex_c9.hex_91.Thm_FunctorialResolution_EmbeddedResolution_MonomialCenter_binaryEncode_eq_sum_image
-- name    : FunctorialResolution.EmbeddedResolution.MonomialCenter.binaryEncode_eq_sum_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:10:35.861664+00:00
-- url     : https://prove2.me/theorems/c991c43c-108b-5964-81f0-cc847ee0f78d
-- title:
--   Monomial Center: binary Encode eq sum image
-- statement:
--   The Monomial Center construction uses the binary Encode eq sum image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MonomialCase/LexOrderEncoding.lean#L82-L87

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

theorem FunctorialResolution.EmbeddedResolution.MonomialCenter.binaryEncode_eq_sum_image {n : ℕ} (J : Finset (Fin n)) :
    _root_.FunctorialResolution.EmbeddedResolution.binaryEncode J = ∑ e ∈ J.image (reversedIndex n), 2 ^ e := by sorry
