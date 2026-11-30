-- Prove2me | Theorems.hex_8c.hex_01.Thm_GlobalTheory_CompanionTheory_KMajSum_term_le
-- name    : GlobalTheory.CompanionTheory.KMajSum.term_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:37.571646+00:00
-- url     : https://prove2.me/theorems/8c01c772-6676-4bfe-89d9-9ebf0aa5fb8b
-- title:
--   KMaj Sum: term le
-- statement:
--   The KMaj Sum construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L125-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeHeightSeries.lean#L125-L153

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

theorem GlobalTheory.CompanionTheory.KMajSum.term_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((1 + x + y) ^ 5 * (1 + z) ^ 3)⁻¹ ≤
      ((1 + x) ^ (5 / 2 : ℝ))⁻¹ * (((1 + y) ^ (5 / 2 : ℝ))⁻¹ * ((1 + z) ^ (5 / 2 : ℝ))⁻¹) := by sorry
