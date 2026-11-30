-- Prove2me | Theorems.hex_c3.hex_16.Thm_ReciprocityTheory_L2DbarEstimates_F_enorm_integral_sub_mul_le
-- name    : ReciprocityTheory.L2DbarEstimates.F.enorm_integral_sub_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:32.349153+00:00
-- url     : https://prove2.me/theorems/c316bdf6-eb86-5ad0-86bf-a633d23b8e69
-- title:
--   F: enorm integral sub mul le
-- statement:
--   The F construction uses the enorm integral sub mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ClosedCoreOfRegM.lean#L11-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ClosedCoreOfRegM.lean#L11-L61

import Definitions.hex_c3.hex_7b.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ExistsLintegralCompactLe
import Definitions.hex_c8.hex_65.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_RegMDbEqZeroOfNotMem
import Definitions.hex_e5.hex_15.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedCoreOfRegM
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
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.enorm_integral_sub_mul_le (n : ℕ) {M : Type*} [MeasurableSpace M] (z : M → V n)
    (ψ : M → ℝ) (hψ : Measurable ψ) (f F g : M → ℂ) (hf : AEStronglyMeasurable f (vol n z))
    (hF : AEStronglyMeasurable F (vol n z)) (hg : AEStronglyMeasurable g (vol n z)) :
    ‖∫ x, (f x - F x) * g x ∂vol n z‖ₑ ≤
      wint n z (fun x => F x - f x) ψ ^ (1 / 2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2 * Real.exp (ψ x)) ∂vol n z) ^ (1 / 2 : ℝ) := by sorry
