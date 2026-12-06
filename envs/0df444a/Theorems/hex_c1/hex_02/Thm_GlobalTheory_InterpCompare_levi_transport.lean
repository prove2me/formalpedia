-- Prove2me | Theorems.hex_c1.hex_02.Thm_GlobalTheory_InterpCompare_levi_transport
-- name    : GlobalTheory.InterpCompare.levi_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:15.061964+00:00
-- url     : https://prove2.me/theorems/c102d61e-72f8-5de8-91a7-7cfce2317454
-- title:
--   Interp Compare: levi transport
-- statement:
--   The Interp Compare construction uses the levi transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/DifferentiableChart.lean#L47-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/DifferentiableChart.lean#L47-L125

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_cd.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfA
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_cd.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfL
import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_ff.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CuspStatementPf
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_9f.hex_63.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_RhGradFPfA
import Definitions.hex_e7.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_FirstMinimumInvariantContinuousPos
import Definitions.hex_de.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_InterpolationPeaks
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_OneAddInvFirstMinimumLeOfMajorants
import Definitions.hex_8b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LeviFormWeightMetricOrthonormalDiagonal
import Definitions.hex_14.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_BorelDiagNeZero
import Definitions.hex_7a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_PhlaBlockWtCpt
import Definitions.hex_20.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_SqLeQyOfLeFirstMinimum
import Definitions.hex_2f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsInvariantGe
import Definitions.hex_be.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CfwMOfExtraBounds
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InterpCompare
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open MeasureTheory Topology
open scoped ContDiff ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.InterpCompare.levi_transport (X : Data E r) {x0 x1 : Frame X.Ψ r} (ho : IsOrth X x1) {z z1 : V (nd X)}
    (hz : z ∈ OmF X x0) (hz1 : z1 ∈ OmF X x1) {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r)
    (hxb : cpt X x0 z = rmul (cpt X x1 z1) b) (ξ : Fin (nd X) → ℂ) :
    ∃ ξ' : Fin (nd X) → ℂ, (∀ la, leviM X (phla X la) x0 z ξ = leviM X (phla X la) x1 z1 ξ') ∧
      ∀ ψ : Frame X.Ψ r → ℝ, IsInvFn X ψ → ContDiffAt ℝ 2 (fun w => ψ (cpt X x1 w)) z1 →
        leviM X ψ x0 z ξ = leviM X ψ x1 z1 ξ' := by sorry
