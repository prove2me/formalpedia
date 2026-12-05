-- Prove2me | Theorems.hex_65.hex_9d.Thm_GlobalTheory_T_rapidlyDecreasingKernel_mul_adjointConjCoefficient
-- name    : GlobalTheory.T.rapidlyDecreasingKernel_mul_adjointConjCoefficient
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:22:17.897512+00:00
-- url     : https://prove2.me/theorems/659d5dc4-1b52-5d70-bc25-859af334258b
-- title:
--   T: rapidly Decreasing Kernel mul adjoint Conj Coefficient
-- statement:
--   The T construction uses the rapidly Decreasing Kernel mul adjoint Conj Coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficientStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RapidlyDecreasingKernelMulAdjointConjCoefficientStatement.lean#L6-L9

import Mathlib
import Definitions.hex_81.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficient
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rapidlyDecreasingKernel_mul_adjointConjCoefficient : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ →
      ∀ p, IsRapidInf ν (fun x => k x * adCoef (γ x) p) γ := by sorry
