-- Prove2me | Theorems.hex_4e.hex_24.Thm_GlobalTheory_PullSmooth_repr_mul
-- name    : GlobalTheory.PullSmooth.repr_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:12:55.837541+00:00
-- url     : https://prove2.me/theorems/4e24c446-4924-59e7-a5c1-f3fe76b70416
-- title:
--   Pull Smooth: repr mul
-- statement:
--   The Pull Smooth construction uses the repr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReprPullbackComplexFormFderiv.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnReprPullbackComplexFormFderiv.lean#L9-L15

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_74.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReprPullbackComplexFormFderiv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.PullSmooth

theorem GlobalTheory.PullSmooth.repr_mul {m : ℕ} (a b : Alt m) (S : Finset (Fin (m + m))) :
    (bas m).repr (a * b) S = ∑ S₁, ∑ S₂, (bas m).repr a S₁ * (bas m).repr b S₂ *
      (bas m).repr (bas m S₁ * bas m S₂) S := by sorry
