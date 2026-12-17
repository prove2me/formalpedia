-- Prove2me | Theorems.hex_89.hex_fd.Thm_GlobalTheory_LineForm_OmReal_isType_ofValues
-- name    : GlobalTheory.LineForm.OmReal.isType_ofValues
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:43:13.100029+00:00
-- url     : https://prove2.me/theorems/89fda25d-d69e-57f3-afbd-98370e0d273f
-- title:
--   Om Real: is Type of Values
-- statement:
--   The Om Real construction uses the is Type of Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L76-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L76-L99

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

theorem GlobalTheory.LineForm.OmReal.isType_ofValues (α : V n → V n → ℂ) : IsType 1 1 (ofValues α : Alt n) := by sorry
