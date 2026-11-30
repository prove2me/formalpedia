-- Prove2me | Theorems.hex_a4.hex_44.Thm_GlobalTheory_FlagCurve_toForm_lamA_eq_two_mul_cross
-- name    : GlobalTheory.FlagCurve.toForm_lamA_eq_two_mul_cross
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:57.734044+00:00
-- url     : https://prove2.me/theorems/a44487fc-8461-56d1-b355-96ac0541e709
-- title:
--   Flag Curve: to Form lam A eq two mul cross
-- statement:
--   The Flag Curve construction uses the to Form lam A eq two mul cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLambdaEqTwoSumCrossing.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormLambdaEqTwoSumCrossing.lean#L9-L44

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve

theorem GlobalTheory.FlagCurve.toForm_lamA_eq_two_mul_cross (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) :
    (toForm (lamA ι N j) : FormPol ι N) = 2 * ∑ s ∈ crSet ι N j, X s := by sorry
