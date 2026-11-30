-- Prove2me | Theorems.hex_aa.hex_0a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_kappa_window_bound
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.kappa_window_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:38:01.134166+00:00
-- url     : https://prove2.me/theorems/aa0ad01d-f92d-4689-b1d5-0372e74ff5db
-- title:
--   Truncated Series Counting Bounds: kappa window bound
-- statement:
--   The Truncated Series Counting Bounds construction uses the kappa window bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/KapWin.lean#L24-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/KapWin.lean#L24-L73

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d6.hex_38.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_KapWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Finset

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.kappa_window_bound : KapWin := by sorry
