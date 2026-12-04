-- Prove2me | Theorems.hex_a9.hex_92.Thm_GlobalTheory_T_integral_archimedeanMatrices_leftMul_jacobian
-- name    : GlobalTheory.T.integral_archimedeanMatrices_leftMul_jacobian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:45.034763+00:00
-- url     : https://prove2.me/theorems/a992e750-1b54-542a-b5ec-f8ca47e990af
-- title:
--   T: integral archimedean Matrices left Mul jacobian
-- statement:
--   The T construction uses the integral archimedean Matrices left Mul jacobian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralArchimedeanMatricesLeftMulJacobianStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralArchimedeanMatricesLeftMulJacobianStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobian
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_cb.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralArchimedeanMatricesLeftMulJacobianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_archimedeanMatrices_leftMul_jacobian : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (A : GL (Fin n) (Cinf E)) (F : (Fin n → Fin n → Cinf E) → ℂ), ∫ a, F a = ∫ h : (Fin n → Fin n → Cinf E), ((jacInf (A : Matrix (Fin n) (Fin n) (Cinf E)) : ℝ) : ℂ) * F (fun i j => ((A : Matrix (Fin n) (Fin n) (Cinf E)) * Matrix.of h) i j) := by sorry
