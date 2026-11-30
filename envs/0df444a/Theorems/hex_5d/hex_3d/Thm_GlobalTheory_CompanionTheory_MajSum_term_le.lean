-- Prove2me | Theorems.hex_5d.hex_3d.Thm_GlobalTheory_CompanionTheory_MajSum_term_le
-- name    : GlobalTheory.CompanionTheory.MajSum.term_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:29.093151+00:00
-- url     : https://prove2.me/theorems/5d3d23db-7436-4404-bd58-ce3b19454d8b
-- title:
--   Maj Sum: term le
-- statement:
--   The Maj Sum construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L21-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L21-L69

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum

theorem GlobalTheory.CompanionTheory.MajSum.term_le {x y z c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hc : 1 ≤ c) :
    ((1 + x / c + y / c) ^ 3 * (1 + z / c) ^ 2)⁻¹ ≤
      c ^ 5 * (((1 + x) ^ (3 / 2 : ℝ))⁻¹ * (((1 + y) ^ (3 / 2 : ℝ))⁻¹ * ((1 + z) ^ (2 : ℝ))⁻¹)) := by sorry
