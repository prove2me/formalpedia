-- Prove2me | Theorems.hex_60.hex_48.Thm_GlobalTheory_T_shift_functional_linear_root_power
-- name    : GlobalTheory.T.shift_functional_linear_root_power
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:44.227157+00:00
-- url     : https://prove2.me/theorems/6048b151-7214-5ca1-9942-0e4f4f00e55b
-- title:
--   T: shift functional linear root power
-- statement:
--   The T construction uses the shift functional linear root power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalLinearRootPowerStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShiftFunctionalLinearRootPowerStatement.lean#L8-L9

import Mathlib
import Definitions.hex_67.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPower
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.shift_functional_linear_root_power : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (u : ι → Fin N → ℝ) (τ : ι), shF j τ (linRoot u ^ (dimFl ι N + 1)) = -((dimFl ι N : ℝ) + 1) * flagDeg ι N u * ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), u τ i ∧ totF τ (linRoot u ^ (dimFl ι N + 1)) = -((dimFl ι N : ℝ) + 1) * flagDeg ι N u * ∑ i : Fin N, u τ i := by sorry
