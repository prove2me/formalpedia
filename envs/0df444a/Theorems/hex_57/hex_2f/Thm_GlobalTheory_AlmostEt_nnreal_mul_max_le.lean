-- Prove2me | Theorems.hex_57.hex_2f.Thm_GlobalTheory_AlmostEt_nnreal_mul_max_le
-- name    : GlobalTheory.AlmostEt.nnreal_mul_max_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:29:45.796793+00:00
-- url     : https://prove2.me/theorems/572f750f-6aeb-450b-95b8-e1b020f13427
-- title:
--   Almost Et: nnreal mul max le
-- statement:
--   The Almost Et construction uses the nnreal mul max le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsImprovedApproxKummerGenerator.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsImprovedApproxKummerGenerator.lean#L10-L13

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLeStatement
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsImprovedApproxKummerGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt

theorem GlobalTheory.AlmostEt.nnreal_mul_max_le (a b c : ℝ≥0) (hc : c ≤ 1) : c * max a b ≤ max a (c * b) := by sorry
