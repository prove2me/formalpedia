-- Prove2me | Theorems.hex_58.hex_d7.Thm_GlobalTheory_FlagCurveCore_coeff_coProd_pred
-- name    : GlobalTheory.FlagCurveCore.coeff_coProd_pred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:09.720919+00:00
-- url     : https://prove2.me/theorems/58d76b03-38d6-5ca7-b32b-28ac7cb241c1
-- title:
--   Flag Curve Core: coeff co Prod pred
-- statement:
--   The Flag Curve Core construction uses the coeff co Prod pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L92-L97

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

theorem GlobalTheory.FlagCurveCore.coeff_coProd_pred {E R : Type} [DecidableEq E] [CommRing R] [Nontrivial R] (A : Finset E) (f : E → R) :
    (coProd A fun q => Polynomial.X - Polynomial.C (f q)).coeff (A.card - 1) = (A.card : R) := by sorry
