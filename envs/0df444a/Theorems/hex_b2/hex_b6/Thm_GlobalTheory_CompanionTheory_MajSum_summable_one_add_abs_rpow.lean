-- Prove2me | Theorems.hex_b2.hex_b6.Thm_GlobalTheory_CompanionTheory_MajSum_summable_one_add_abs_rpow
-- name    : GlobalTheory.CompanionTheory.MajSum.summable_one_add_abs_rpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:52.56195+00:00
-- url     : https://prove2.me/theorems/b2b61283-3532-4bf7-b12b-db37c30d4d21
-- title:
--   Maj Sum: summable one add abs rpow
-- statement:
--   The Maj Sum construction uses the summable one add abs rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L7-L19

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

theorem GlobalTheory.CompanionTheory.MajSum.summable_one_add_abs_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ s)⁻¹ := by sorry
