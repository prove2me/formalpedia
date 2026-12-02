-- Prove2me | Theorems.hex_b7.hex_b1.Thm_GlobalTheory_FrameSumBound_isUpq_frame
-- name    : GlobalTheory.FrameSumBound.isUpq_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:27.633442+00:00
-- url     : https://prove2.me/theorems/b7b167c6-65f1-516b-94cc-e204b6f73243
-- title:
--   Frame Sum Bound: is Upq frame
-- statement:
--   The Frame Sum Bound construction uses the is Upq frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IsUpqSubmatrix.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/IsUpqSubmatrix.lean#L61-L69

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.FrameSumBound.isUpq_frame {r : ℕ} (X : Data E r) {x0 y : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hy : IsOrth X y) (τ : X.Ψ) :
    IsUpq (((mat x0 τ)⁻¹ * mat y τ).submatrix (swapIdx X.p0_le) (swapIdx X.p0_le)) := by sorry
