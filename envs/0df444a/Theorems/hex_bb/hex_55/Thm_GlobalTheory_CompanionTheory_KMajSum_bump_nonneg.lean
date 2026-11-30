-- Prove2me | Theorems.hex_bb.hex_55.Thm_GlobalTheory_CompanionTheory_KMajSum_bump_nonneg
-- name    : GlobalTheory.CompanionTheory.KMajSum.bump_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:52:11.859844+00:00
-- url     : https://prove2.me/theorems/bb55f4a7-0057-52a4-b8f7-61ed362e30e4
-- title:
--   KMaj Sum: bump nonneg
-- statement:
--   The KMaj Sum construction uses the bump nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L76-L79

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

theorem GlobalTheory.CompanionTheory.KMajSum.bump_nonneg (w : InfinitePlace K) (M : ℕ) (x : K) : 0 ≤ bump w M x := by sorry
