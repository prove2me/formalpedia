-- Prove2me | Theorems.hex_6c.hex_d0.Thm_GlobalTheory_CompanionTheory_KMajSum_norm_mixedEmbedding_le
-- name    : GlobalTheory.CompanionTheory.KMajSum.norm_mixedEmbedding_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:27.220862+00:00
-- url     : https://prove2.me/theorems/6cd00a15-3b1b-5e5a-b47c-3e387fd7d4bf
-- title:
--   KMaj Sum: norm mixed Embedding le
-- statement:
--   The KMaj Sum construction uses the norm mixed Embedding le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L22-L26

import Mathlib
import Definitions.hex_09.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Filter Topology
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMajSum
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.KMajSum.norm_mixedEmbedding_le {w : InfinitePlace K} (hall : ∀ v : InfinitePlace K, v = w) (x : K) :
    ‖mixedEmbedding K x‖ ≤ w x := by sorry
