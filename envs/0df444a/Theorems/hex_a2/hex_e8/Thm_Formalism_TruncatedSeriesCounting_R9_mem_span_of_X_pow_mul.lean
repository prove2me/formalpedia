-- Prove2me | Theorems.hex_a2.hex_e8.Thm_Formalism_TruncatedSeriesCounting_R9_mem_span_of_X_pow_mul
-- name    : Formalism.TruncatedSeriesCounting.R9.mem_span_of_X_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:37:13.364667+00:00
-- url     : https://prove2.me/theorems/a2e8b315-03d7-54e9-abb6-bfb803b480a8
-- title:
--   R9: mem span of X pow mul
-- statement:
--   The R9 construction uses the mem span of X pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CancelQ.lean#L9-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CancelQ.lean#L9-L39

import Definitions.hex_5b.hex_14.Def_Formalism_TruncatedSeriesCounting_LengthQuotientLeOfPowSMul
import Definitions.hex_c1.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CancelQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.R9
open PowerSeries

theorem Formalism.TruncatedSeriesCounting.R9.mem_span_of_X_pow_mul : CancelQ := by sorry
