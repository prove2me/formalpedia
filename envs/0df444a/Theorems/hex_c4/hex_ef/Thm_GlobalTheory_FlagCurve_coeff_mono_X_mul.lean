-- Prove2me | Theorems.hex_c4.hex_ef.Thm_GlobalTheory_FlagCurve_coeff_mono_X_mul
-- name    : GlobalTheory.FlagCurve.coeff_mono_X_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:55:10.518463+00:00
-- url     : https://prove2.me/theorems/c4efa752-b28f-5cb5-be40-35dd9c9a6971
-- title:
--   Flag Curve: coeff mono X mul
-- statement:
--   The Flag Curve construction uses the coeff mono X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockFormCurveClassDegreeSum.lean#L21-L25

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_MultinomCoeff_coeff_mono_X_mul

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

theorem GlobalTheory.FlagCurve.coeff_mono_X_mul {σ : Type} [DecidableEq σ] (R : Finset σ) (p : σ) (hp : p ∈ R)
    (ω : MvPolynomial σ ℝ) : coeff (mono R) (X p * ω) = coeff (mono (R.erase p)) ω := by sorry
