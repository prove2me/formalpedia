-- Prove2me | Theorems.hex_75.hex_95.Thm_GlobalTheory_MinorRatioNear_dmin_cpt_eq
-- name    : GlobalTheory.MinorRatioNear.dmin_cpt_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:33:18.293512+00:00
-- url     : https://prove2.me/theorems/75954aa5-6a57-5306-ac7d-5a936f0e35f7
-- title:
--   Minor Ratio Near: dmin cpt eq
-- statement:
--   The Minor Ratio Near construction uses the dmin cpt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L211-L215

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_eb.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfB
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.MinorRatioNear
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.MinorRatioNear.dmin_cpt_eq {r : ℕ} (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hx : IsOrth X x) (z : V (nd X)) (τ : X.Ψ) (i : Fin (r + 1)) :
    dmin X.Gm (cpt X x z) τ i = dmin X.Gm (cpt X x0 z) τ i := by sorry
