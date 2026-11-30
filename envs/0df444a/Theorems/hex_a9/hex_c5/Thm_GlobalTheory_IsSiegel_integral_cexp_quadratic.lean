-- Prove2me | Theorems.hex_a9.hex_c5.Thm_GlobalTheory_IsSiegel_integral_cexp_quadratic
-- name    : GlobalTheory.IsSiegel.integral_cexp_quadratic
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:56:49.874449+00:00
-- url     : https://prove2.me/theorems/a9c59078-e67e-461a-8402-d2c5b074185c
-- title:
--   Is Siegel: integral cexp quadratic
-- statement:
--   The Is Siegel construction uses the integral cexp quadratic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsEqTransposeMulDiagonalMul.lean#L175-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/ExistsEqTransposeMulDiagonalMul.lean#L175-L185

import Mathlib
import Definitions.hex_69.hex_88.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsEventuallyNormRiemannThetaTermLe
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_SummableLatticeExpNegPiMulNormSqDiv
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real
noncomputable section
open GlobalTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.IsSiegel.integral_cexp_quadratic {σ : Matrix ι ι ℂ} (h : IsSiegel σ) (w : ι → ℂ) :
    ∫ x : ι → ℝ, cexp (2 * π * I * (((fun i => (x i : ℂ)) ⬝ᵥ (σ *ᵥ fun i => (x i : ℂ))) / 2 +
        (fun i => (x i : ℂ)) ⬝ᵥ w)) =
      siegelGaussIntegral σ * cexp (-(π * I) * (w ⬝ᵥ (σ⁻¹ *ᵥ w))) := by sorry
