-- Prove2me | Theorems.hex_d0.hex_02.Thm_ReciprocityTheory_L2DbarEstimates_F_cut_lint_lin
-- name    : ReciprocityTheory.L2DbarEstimates.F.cut_lint_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T10:57:11.200263+00:00
-- url     : https://prove2.me/theorems/d002bdce-f7fa-42a1-b170-728678f1785e
-- title:
--   F: cut lint lin
-- statement:
--   The F construction uses the cut lint lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Cutoff.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/Localization/Cutoff.lean#L78-L84

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_50.hex_72.Def_ReciprocityTheory_L2DbarEstimates_Localization_CutoffA
import Definitions.hex_c2.hex_0b.Def_ReciprocityTheory_L2DbarEstimates_Localization_Cutoff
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

theorem ReciprocityTheory.L2DbarEstimates.F.cut_lint_lin {M : Type*} [MeasurableSpace M] (μ : Measure M) (G H : M → ℝ≥0∞)
    (hG : AEMeasurable G μ) (p q : ℝ) (hGf : ∫⁻ x, G x ∂μ < ⊤) (hHf : ∫⁻ x, H x ∂μ < ⊤) :
    ∫⁻ x, (ENNReal.ofReal p * G x + ENNReal.ofReal q * H x) ∂μ < ⊤ := by sorry
