-- Prove2me | Theorems.hex_a0.hex_c9.Thm_GlobalTheory_FlagCurveCore_ends_apply
-- name    : GlobalTheory.FlagCurveCore.ends_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:34.410505+00:00
-- url     : https://prove2.me/theorems/a0c9b233-446a-54e0-aa42-e59686717486
-- title:
--   Flag Curve Core: ends apply
-- statement:
--   The Flag Curve Core construction uses the ends apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L232-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L232-L232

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
omit [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.FlagCurveCore.ends_apply (e : ι × Fin N × Fin N) : ends e = ((e.1, e.2.1), (e.1, e.2.2)) := by sorry
