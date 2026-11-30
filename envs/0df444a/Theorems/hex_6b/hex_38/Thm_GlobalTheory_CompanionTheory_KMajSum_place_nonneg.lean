-- Prove2me | Theorems.hex_6b.hex_38.Thm_GlobalTheory_CompanionTheory_KMajSum_place_nonneg
-- name    : GlobalTheory.CompanionTheory.KMajSum.place_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:07.053252+00:00
-- url     : https://prove2.me/theorems/6b386af2-91be-5a7d-add0-b3353e4d268b
-- title:
--   KMaj Sum: place nonneg
-- statement:
--   The KMaj Sum construction uses the place nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L10-L12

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

theorem GlobalTheory.CompanionTheory.KMajSum.place_nonneg (w : InfinitePlace K) (x : K) : 0 ≤ w x := by sorry
