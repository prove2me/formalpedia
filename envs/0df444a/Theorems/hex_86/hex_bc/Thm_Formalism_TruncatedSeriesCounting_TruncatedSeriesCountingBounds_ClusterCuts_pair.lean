-- Prove2me | Theorems.hex_86.hex_bc.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_pair
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:13:11.538245+00:00
-- url     : https://prove2.me/theorems/86bc767e-731c-4189-858e-6d8ecef28f55
-- title:
--   Cluster Cuts: pair
-- statement:
--   The Cluster Cuts construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L100-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L100-L123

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

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.pair (hC : ClustersZ j th) {f g : ℤ} (hf : th f) (hg : th g) (hfg : f < g)
    (hgf : g ≤ f + j) :
    (∀ i : ℤ, f < i → i < g → ¬ th i) ∧ (∀ i : ℤ, g < i → i ≤ g + j → ¬ th i) := by sorry
