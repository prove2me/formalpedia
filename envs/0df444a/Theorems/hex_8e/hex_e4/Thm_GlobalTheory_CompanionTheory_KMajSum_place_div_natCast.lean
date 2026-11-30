-- Prove2me | Theorems.hex_8e.hex_e4.Thm_GlobalTheory_CompanionTheory_KMajSum_place_div_natCast
-- name    : GlobalTheory.CompanionTheory.KMajSum.place_div_natCast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:43.512991+00:00
-- url     : https://prove2.me/theorems/8ee4049b-4c44-4009-a081-dee1d9152fe2
-- title:
--   KMaj Sum: place div nat Cast
-- statement:
--   The KMaj Sum construction uses the place div nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L81-L84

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

theorem GlobalTheory.CompanionTheory.KMajSum.place_div_natCast (w : InfinitePlace K) {M : ℕ} (x : K) :
    w (x / (M : K)) = w x / M := by sorry
