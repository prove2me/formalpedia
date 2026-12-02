-- Prove2me | Theorems.hex_8a.hex_2d.Thm_GlobalTheory_MinorRatioNear_neg_sum_rows
-- name    : GlobalTheory.MinorRatioNear.neg_sum_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:33:19.131875+00:00
-- url     : https://prove2.me/theorems/8a2d28e9-0729-54a3-a975-0d6cff8d70a3
-- title:
--   Minor Ratio Near: neg sum rows
-- statement:
--   The Minor Ratio Near construction uses the neg sum rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusHaarMeasure/MulSgnMatMulConjTranspose.lean#L66-L85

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

theorem GlobalTheory.MinorRatioNear.neg_sum_rows {r p : ℕ} (hp : p ≤ r) {g : Matrix (Fin r) (Fin r) ℂ}
    (h : g * sgnMat r p * gᴴ = sgnMat r p) (v : Fin p → ℂ) :
    ∑ i, ‖v i‖ ^ 2 + ∑ a ∈ Finset.univ.filter (fun a : Fin r => ¬ (a : ℕ) < p),
        ‖(v ᵥ* g.submatrix (Fin.castLE hp) id) a‖ ^ 2 =
      ∑ i : Fin p, ‖(v ᵥ* g.submatrix (Fin.castLE hp) (Fin.castLE hp)) i‖ ^ 2 := by sorry
