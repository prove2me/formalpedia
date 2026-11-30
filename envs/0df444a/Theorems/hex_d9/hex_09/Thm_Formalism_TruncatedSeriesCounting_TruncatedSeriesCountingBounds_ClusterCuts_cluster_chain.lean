-- Prove2me | Theorems.hex_d9.hex_09.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_cluster_chain
-- name    : Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.cluster_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:28:42.106319+00:00
-- url     : https://prove2.me/theorems/d909d56c-f21e-5032-b373-0d20831562b4
-- title:
--   Cluster Cuts: cluster chain
-- statement:
--   The Cluster Cuts construction uses the cluster chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L125-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TruncatedSeriesCounting/TruncatedSeriesProofs/CutsExist.lean#L125-L188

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

theorem Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingBounds.ClusterCuts.cluster_chain (hC : ClustersZ j th) (hj : 1 ≤ j) (B : ℤ) (hB : th B)
    (hBl : ∀ i : ℤ, B < i → i ≤ B + j → ¬ th i) :
    ∀ (N : ℕ) (a : ℤ), B - a ≤ N → a < B → (∀ i : ℤ, a < i → i ≤ a + j → ¬ th i) →
      Chain j th a B := by sorry
