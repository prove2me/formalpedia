-- Prove2me | Theorems.hex_b8.hex_c3.Thm_GlobalTheory_FlagPoly_DerivPow_degFl_pderiv_pow
-- name    : GlobalTheory.FlagPoly.DerivPow.degFl_pderiv_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:29.432805+00:00
-- url     : https://prove2.me/theorems/b8c330da-40d5-5ae5-9b56-492629f7b18a
-- title:
--   Deriv Pow: deg Fl pderiv pow
-- statement:
--   The Deriv Pow construction uses the deg Fl pderiv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalLinearRootPower.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalLinearRootPower.lean#L16-L26

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_67.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DerivPow
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagPoly.DerivPow.degFl_pderiv_pow (u : ι → Fin N → ℝ) (τ : ι) (i : Fin N) :
    degFl ι N (pderiv (τ, i) (linRoot u ^ (dimFl ι N + 1))) =
      -((dimFl ι N : ℝ) + 1) * flagDeg ι N u * u τ i := by sorry
