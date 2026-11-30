-- Prove2me | Theorems.hex_64.hex_85.Thm_GlobalTheory_FlagCurve_coeff_curveCl_cr
-- name    : GlobalTheory.FlagCurve.coeff_curveCl_cr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:25:20.870138+00:00
-- url     : https://prove2.me/theorems/6485cceb-8a6e-5999-a21d-c366381bdf83
-- title:
--   Flag Curve: coeff curve Cl cr
-- statement:
--   The Flag Curve construction uses the coeff curve Cl cr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L183-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L183-L189

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.FlagCurve.coeff_curveCl_cr (N j : ℕ) (hj : j ≤ N) {q : ι × Fin N × Fin N} (hq : q ∈ crSet ι N j) :
    coeff (mono ((winSet ι N j ∪ crSet ι N j).erase q)) (toForm (curveCl ι N j) : FormPol ι N) =
      2 ^ (dimGr ι N j - 1) * ((dimGr ι N j - 1).factorial : ℝ) *
        coeff (mono (winSet ι N j)) (toForm (fibPt ι N j)) := by sorry
