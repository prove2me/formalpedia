-- Prove2me | Theorems.hex_c8.hex_b2.Thm_GlobalTheory_ProdNormSum_const_le_exp
-- name    : GlobalTheory.ProdNormSum.const_le_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:09:21.542655+00:00
-- url     : https://prove2.me/theorems/c8b2e47d-2a73-51a2-8ba9-e1a3560ebc81
-- title:
--   Prod Norm Sum: const le exp
-- statement:
--   The Prod Norm Sum construction uses the const le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L106-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LatticeSumProdNormLeOfProdNormLowerBound.lean#L106-L131

import Mathlib
import Definitions.hex_6d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Finset Filter Topology
open GlobalTheory GlobalTheory.ProdNormSum

theorem GlobalTheory.ProdNormSum.const_le_exp (n : ℕ) :
    (3 : ℝ) ^ (2 * n + 5) * ((3 / 2) ^ (2 * n + 4) * ((n : ℝ) / 2 * 4 ^ n)) ≤
      Real.exp (6 * n + 9) := by sorry
