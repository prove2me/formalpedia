-- Prove2me | Theorems.hex_86.hex_9e.Thm_GlobalTheory_LineForm_OmReal_coordVec_expand
-- name    : GlobalTheory.LineForm.OmReal.coordVec_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:15:09.600552+00:00
-- url     : https://prove2.me/theorems/869ea363-ee90-5539-bf60-539978e97b83
-- title:
--   Om Real: coord Vec expand
-- statement:
--   The Om Real construction uses the coord Vec expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L20-L22

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.OmReal
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder ComplexConjugate
variable {n : ℕ}

theorem GlobalTheory.LineForm.OmReal.coordVec_expand (w : V n) : w = ∑ a, w a • coordVec a := by sorry
