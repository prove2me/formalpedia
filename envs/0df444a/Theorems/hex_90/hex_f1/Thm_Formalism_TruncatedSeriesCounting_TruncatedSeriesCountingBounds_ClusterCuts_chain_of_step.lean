-- Prove2me | Theorems.hex_90.hex_f1.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_chain_of_step
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.chain_of_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:29:14.429543+00:00
-- url     : https://prove2.me/theorems/90f14850-f928-4573-8116-3feb51522c88
-- title:
--   Cluster Cuts: chain of step
-- statement:
--   The Cluster Cuts construction uses the chain of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L24-L29

import Definitions.hex_7f.hex_b2.Def_Formalism_TruncatedSeriesCounting_PowMemSpanOfMemSpanLinearDistinguished
import Definitions.hex_33.hex_e3.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_CutsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds
open Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts
variable (j : ℕ) (th : ℤ → Prop) [DecidablePred th]
variable {j th}

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.chain_of_step {a b : ℤ} (h : Step j th a b) : Chain j th a b := by sorry
