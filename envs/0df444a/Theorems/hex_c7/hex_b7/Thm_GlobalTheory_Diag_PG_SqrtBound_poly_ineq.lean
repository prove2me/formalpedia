-- Prove2me | Theorems.hex_c7.hex_b7.Thm_GlobalTheory_Diag_PG_SqrtBound_poly_ineq
-- name    : GlobalTheory.Diag.PG.SqrtBound.poly_ineq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:26:36.734251+00:00
-- url     : https://prove2.me/theorems/c7b7b708-5ca6-59ea-a6d4-878f28ae8b3e
-- title:
--   Sqrt Bound: poly ineq
-- statement:
--   The Sqrt Bound construction uses the poly ineq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsSizeComparisons.lean#L10-L14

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

theorem GlobalTheory.Diag.PG.SqrtBound.poly_ineq {t K a : ℝ} (ht2 : 2 ≤ t) (htK : K ≤ t) (ha : a ≤ K) : a * t + t ^ 2 ≤ t ^ 4 / 2 := by sorry
