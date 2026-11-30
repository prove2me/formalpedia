-- Prove2me | Theorems.hex_59.hex_1d.Thm_GlobalTheory_CompanionTheory_KMajSum_summable_integers
-- name    : GlobalTheory.CompanionTheory.KMajSum.summable_integers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:44.677806+00:00
-- url     : https://prove2.me/theorems/591de56f-1cb5-4503-b8d1-5f1e8f3faf00
-- title:
--   KMaj Sum: summable integers
-- statement:
--   The KMaj Sum construction uses the summable integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L28-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L28-L71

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

theorem GlobalTheory.CompanionTheory.KMajSum.summable_integers (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (w : InfinitePlace K) {s : ℝ} (hs : 2 < s) :
    Summable fun a : 𝓞 K => ((1 + w (a : K)) ^ s)⁻¹ := by sorry
