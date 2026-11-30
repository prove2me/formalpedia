-- Prove2me | Theorems.hex_57.hex_41.Thm_GlobalTheory_FlagPoly_TestClass_pLow_add_pHigh
-- name    : GlobalTheory.FlagPoly.TestClass.pLow_add_pHigh
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:36.777952+00:00
-- url     : https://prove2.me/theorems/574156c6-c9eb-4d0c-861e-30554728c2f1
-- title:
--   Test Class: p Low add p High
-- statement:
--   The Test Class construction uses the p Low add p High property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CurveClassDegreeComputations.lean#L25-L29

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalPowerSumStatement
import Definitions.hex_a8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.TestClass
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.TestClass.pLow_add_pHigh (j : ℕ) (τ : ι) (k : ℕ) :
    (pLow j τ k + pHigh j τ k : Pol ι N) = pSum τ k := by sorry
