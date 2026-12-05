-- Prove2me | Theorems.hex_d6.hex_b5.Thm_GlobalTheory_T_mooreDeterminant_eq_unramified_mul_period
-- name    : GlobalTheory.T.mooreDeterminant_eq_unramified_mul_period
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:51.024971+00:00
-- url     : https://prove2.me/theorems/d6b50204-c46a-5376-aa6d-c75e6cfdcef4
-- title:
--   T: moore Determinant eq unramified mul period
-- statement:
--   The T construction uses the moore Determinant eq unramified mul period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MooreDeterminantEqUnramifiedMulPeriodStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MooreDeterminantEqUnramifiedMulPeriodStatement.lean#L7-L8

import Mathlib
import Definitions.hex_29.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriod
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_b3.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MooreDeterminantEqUnramifiedMulPeriodStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mooreDeterminant_eq_unramified_mul_period : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (h : ℕ), 0 < h → ∀ a : Fin h → P.R.B, (∀ j, P.φB^[h] (a j) = (l : P.R.B) * a j) → (∀ (i : ℕ) j, ev P i (a j) ∈ Fil P 0) → (Matrix.of fun i j : Fin h => P.φB^[i] (a j)).det ≠ 0 → P.ιB (Matrix.of fun i j : Fin h => P.φB^[i] (a j)).det ∈ Fil P 1 → ∃ κ : ↥(MaximalUnramifiedExtension l), κ ≠ 0 ∧ (Matrix.of fun i j : Fin h => P.φB^[i] (a j)).det = algebraMap ↥(MaximalUnramifiedExtension l) P.R.B κ * P.tB := by sorry
