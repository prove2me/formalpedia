-- Prove2me | Theorems.hex_77.hex_53.Thm_GlobalTheory_FlagCurveCore_apolar_monomial_left
-- name    : GlobalTheory.FlagCurveCore.apolar_monomial_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:09:16.467884+00:00
-- url     : https://prove2.me/theorems/77530ff6-458f-5aa6-a533-477bfec74aab
-- title:
--   Flag Curve Core: apolar monomial left
-- statement:
--   The Flag Curve Core construction uses the apolar monomial left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L210-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L210-L220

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

theorem GlobalTheory.FlagCurveCore.apolar_monomial_left {V : Type} [Fintype V] [DecidableEq V] (e : V →₀ ℕ) (k : ℝ) (Q : MvPolynomial V ℝ) :
    apolar (monomial e k) Q = (k * ∏ x, ((e x).factorial : ℝ)) * coeff e Q := by sorry
