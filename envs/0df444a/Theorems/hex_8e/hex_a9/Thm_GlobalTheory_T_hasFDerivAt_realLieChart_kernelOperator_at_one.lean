-- Prove2me | Theorems.hex_8e.hex_a9.Thm_GlobalTheory_T_hasFDerivAt_realLieChart_kernelOperator_at_one
-- name    : GlobalTheory.T.hasFDerivAt_realLieChart_kernelOperator_at_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:47.792656+00:00
-- url     : https://prove2.me/theorems/8ea94d95-774b-50ba-a9d1-4e6522454479
-- title:
--   T: has FDeriv At real Lie Chart kernel Operator at one
-- statement:
--   The T construction uses the has FDeriv At real Lie Chart kernel Operator at one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOneStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasFDerivAtRealLieChartKernelOperatorAtOneStatement.lean#L6-L11

import Mathlib
import Definitions.hex_8d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOne
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_d2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealLieChartKernelOperatorAtOneStatement
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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

theorem GlobalTheory.T.hasFDerivAt_realLieChart_kernelOperator_at_one : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a, (∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C) →
    (∀ i, ∃ C : ℝ, ∀ g, ‖(lie E a (lieBasis E a i) φ).1 g‖ ≤ C) → ∀ g,
      HasFDerivAt (chart (kerOp ν k γ φ.1) g)
        (∫ x, k x • (fderiv ℝ (chart φ.1 g) (toL (γ x).val)).comp (rmul (toL (γ x).val)) ∂ν) (oneL E a) := by sorry
