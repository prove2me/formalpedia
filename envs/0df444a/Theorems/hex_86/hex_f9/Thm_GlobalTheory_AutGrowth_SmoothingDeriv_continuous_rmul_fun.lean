-- Prove2me | Theorems.hex_86.hex_f9.Thm_GlobalTheory_AutGrowth_SmoothingDeriv_continuous_rmul_fun
-- name    : GlobalTheory.AutGrowth.SmoothingDeriv.continuous_rmul_fun
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:09:28.95254+00:00
-- url     : https://prove2.me/theorems/86f9d5df-a358-51ce-be22-e36ec71ee612
-- title:
--   Smoothing Deriv: continuous rmul fun
-- statement:
--   The Smoothing Deriv construction uses the continuous rmul fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L70-L79

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.AutGrowth.SmoothingDeriv
omit [IsTotallyComplex E]

theorem GlobalTheory.AutGrowth.SmoothingDeriv.continuous_rmul_fun : Continuous (fun y : Lie E a => rmul y) := by sorry
