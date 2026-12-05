-- Prove2me | Theorems.hex_4d.hex_91.Thm_GlobalTheory_T_blockAction_diagonal_coefficientSpace_smul
-- name    : GlobalTheory.T.blockAction_diagonal_coefficientSpace_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:25:04.898506+00:00
-- url     : https://prove2.me/theorems/4d91df91-da71-59be-bd75-f8f359d6b240
-- title:
--   T: block Action diagonal coefficient Space smul
-- statement:
--   The T construction uses the block Action diagonal coefficient Space smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockActionDiagonalCoefficientSpaceSmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockActionDiagonalCoefficientSpaceSmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockActionDiagonalCoefficientSpaceSmul
import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ec.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockActionDiagonalCoefficientSpaceSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockAction_diagonal_coefficientSpace_smul : ∀ {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → Formalism.BasicNotions.DomWeight n) (c : ι → ℂ) (Q : Formalism.L2.DIV.Pol ℂ ι n), Q ∈ Formalism.L2.DIV.VV ℂ lam → Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => Matrix.diagonal fun _ : Fin n => c τ) Q = (∏ τ, c τ ^ ∑ a, (lam τ).natW a) • Q := by sorry
