-- Prove2me | Theorems.hex_8e.hex_6f.Thm_Formalism_TruncatedSeriesCounting_R9_mem_span_of_C_pow_mul
-- name    : Formalism.TruncatedSeriesCounting.R9.mem_span_of_C_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:37:27.420241+00:00
-- url     : https://prove2.me/theorems/8e6f7676-42c9-4546-a040-039f1663e651
-- title:
--   R9: mem span of C pow mul
-- statement:
--   The R9 construction uses the mem span of C pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CancelC.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CancelC.lean#L9-L26

import Definitions.hex_5b.hex_14.Def_Formalism_TruncatedSeriesCounting_LengthQuotientLeOfPowSMul
import Definitions.hex_30.hex_61.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CancelC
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

theorem Formalism.TruncatedSeriesCounting.R9.mem_span_of_C_pow_mul : CancelC := by sorry
