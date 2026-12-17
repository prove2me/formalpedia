-- Prove2me | Theorems.hex_7e.hex_b2.Thm_GlobalTheory_CxForm_bas_repr_mul
-- name    : GlobalTheory.CxForm.bas_repr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:06:32.685796+00:00
-- url     : https://prove2.me/theorems/7eb25885-bdb9-58ec-b53c-09a31cf16546
-- title:
--   Cx Form: bas repr mul
-- statement:
--   The Cx Form construction uses the bas repr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsComplexFormMul.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnCoefficientsComplexFormMul.lean#L9-L15

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_0f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsComplexFormMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.bas_repr_mul (n : ℕ) (x y : Alt n) (S : Finset (Fin (n + n))) :
    (bas n).repr (x * y) S =
      ∑ T, ∑ U, (bas n).repr x T * (bas n).repr y U * (bas n).repr (bas n T * bas n U) S := by sorry
