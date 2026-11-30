-- Prove2me | Theorems.hex_92.hex_73.Thm_Formalism_TruncatedSeriesCounting_WachCoordinates_remainder_bound_of_tsum
-- name    : Formalism.TruncatedSeriesCounting.WachCoordinates.remainder_bound_of_tsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:49.289953+00:00
-- url     : https://prove2.me/theorems/92732364-aefb-4117-850a-9726e69cd87c
-- title:
--   Wach Coordinates: remainder bound of tsum
-- statement:
--   The Wach Coordinates construction uses the remainder bound of tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/RrBound.lean#L100-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/RrBound.lean#L100-L150

import Definitions.hex_3f.hex_27.Def_Formalism_TruncatedSeriesCounting_AprimeArith
import Definitions.hex_18.hex_30.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_RrBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.WachCoordinates
open Finset

theorem Formalism.TruncatedSeriesCounting.WachCoordinates.remainder_bound_of_tsum : RrBound := by sorry
