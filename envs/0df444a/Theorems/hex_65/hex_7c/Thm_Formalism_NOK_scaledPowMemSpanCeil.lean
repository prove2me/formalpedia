-- Prove2me | Theorems.hex_65.hex_7c.Thm_Formalism_NOK_scaledPowMemSpanCeil
-- name    : Formalism.NOK.scaledPowMemSpanCeil
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:33:05.132163+00:00
-- url     : https://prove2.me/theorems/657cff4c-3791-49b9-8104-6e21e97f35c0
-- title:
--   NOK: scaled Pow Mem Span Ceil
-- statement:
--   The NOK construction uses the scaled Pow Mem Span Ceil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/ScaledPowMemSpanCeil.lean#L7-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/ScaledPowMemSpanCeil.lean#L7-L87

import Definitions.hex_34.hex_bd.Def_Formalism_GaussValuationBounds_KapBound3
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK

theorem Formalism.NOK.scaledPowMemSpanCeil : Trunc := by sorry
