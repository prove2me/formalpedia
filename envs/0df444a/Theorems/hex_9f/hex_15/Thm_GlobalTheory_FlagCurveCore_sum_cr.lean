-- Prove2me | Theorems.hex_9f.hex_15.Thm_GlobalTheory_FlagCurveCore_sum_cr
-- name    : GlobalTheory.FlagCurveCore.sum_cr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:49.023388+00:00
-- url     : https://prove2.me/theorems/9f15e675-c8dc-42c4-ac67-144ed14e5573
-- title:
--   Flag Curve Core: sum cr
-- statement:
--   The Flag Curve Core construction uses the sum cr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L304-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L304-L325

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagCurveCore.sum_cr {M : Type} [AddCommGroup M] [Module ℝ M] {j : ℕ} (hj : j < N) (v : ι × Fin N → M) :
    ∑ q ∈ crSet ι N j, (v (q.1, q.2.1) - v (q.1, q.2.2)) = ∑ x, wt N j (blkOf j x) • v x := by sorry
