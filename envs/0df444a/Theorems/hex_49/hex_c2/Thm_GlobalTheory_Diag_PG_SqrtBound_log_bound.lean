-- Prove2me | Theorems.hex_49.hex_c2.Thm_GlobalTheory_Diag_PG_SqrtBound_log_bound
-- name    : GlobalTheory.Diag.PG.SqrtBound.log_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:56:21.801855+00:00
-- url     : https://prove2.me/theorems/49c281ef-be87-576a-83d0-1d97633c8402
-- title:
--   Sqrt Bound: log bound
-- statement:
--   The Sqrt Bound construction uses the log bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L48-L60

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_3e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsSizeComparisons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG Filter
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.SqrtBound

theorem GlobalTheory.Diag.PG.SqrtBound.log_bound {eps C x K : ℝ} (heps : 0 < eps) (hC : 0 ≤ C) (hx : 1 ≤ x)
    (ht2 : 2 ≤ x ^ (eps / 4)) (htK : K ≤ x ^ (eps / 4)) (hK : 20 * C / eps ≤ K) :
    Real.log x * (5 * C) ≤ x ^ eps / 2 := by sorry
