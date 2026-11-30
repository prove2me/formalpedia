-- Prove2me | Theorems.hex_ab.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_F_closIneq_integrable
-- name    : ReciprocityTheory.L2DbarEstimates.F.closIneq_integrable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:55:58.691159+00:00
-- url     : https://prove2.me/theorems/ab153eca-a9f2-546d-bae5-91d86f92901c
-- title:
--   F: clos Ineq integrable
-- statement:
--   The F construction uses the clos Ineq integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Closure.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Closure.lean#L108-L121

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_60.hex_5f.Def_ReciprocityTheory_L2DbarEstimates_Localization_Closure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.closIneq_integrable {M : Type*} [MeasurableSpace M] {n : ℕ} (μ : Measure M) (φ : M → ℝ)
    (hφ : Measurable φ) (v h : M → V n) (hv : AEStronglyMeasurable v μ)
    (hh : AEStronglyMeasurable h μ)
    (hv2 : ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ 2 * Real.exp (-φ x)) ∂μ < ⊤)
    (hh2 : ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2 * Real.exp (-φ x)) ∂μ < ⊤) :
    Integrable (fun x => ⟪v x, h x⟫_ℂ * (Real.exp (-φ x) : ℂ)) μ := by sorry
