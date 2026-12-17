-- Prove2me | Theorems.hex_d8.hex_85.Thm_GlobalTheory_LineForm_OmReal_dz_mul_dzb
-- name    : GlobalTheory.LineForm.OmReal.dz_mul_dzb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:29:06.855627+00:00
-- url     : https://prove2.me/theorems/d88537f2-a99c-5ae8-adc8-603dcb23e967
-- title:
--   Om Real: dz mul dzb
-- statement:
--   The Om Real construction uses the dz mul dzb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOmegaFormReal.lean#L69-L74

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.LineForm.OmReal.dz_mul_dzb (a b : Fin n) : ∃ ε : ℤ, dz a * dzb b =
    (ε : ℂ) • bas n ({finSumFinEquiv (.inl a)} ∪ {finSumFinEquiv (.inr b)}) := by sorry
