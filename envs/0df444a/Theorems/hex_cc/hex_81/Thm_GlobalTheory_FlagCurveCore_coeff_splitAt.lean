-- Prove2me | Theorems.hex_cc.hex_81.Thm_GlobalTheory_FlagCurveCore_coeff_splitAt
-- name    : GlobalTheory.FlagCurveCore.coeff_splitAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:07.775135+00:00
-- url     : https://prove2.me/theorems/cc817d41-47ca-5ffb-9d73-513a6914b9df
-- title:
--   Flag Curve Core: coeff split At
-- statement:
--   The Flag Curve Core construction uses the coeff split At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L26-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L26-L58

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
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]

theorem GlobalTheory.FlagCurveCore.coeff_splitAt (z : σ) (Q : MvPolynomial σ ℝ) (e : σ →₀ ℕ) (he : e z = 0) (k : ℕ) :
    coeff (e + Finsupp.single z k) Q = coeff e ((splitAt z Q).coeff k) := by sorry
