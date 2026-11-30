-- Prove2me | Theorems.hex_a5.hex_85.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_analyticAt_segre_lift_baf4a02b7077
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_analyticAt_segre_lift_baf4a02b7077
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:08:46.567776+00:00
-- url     : https://prove2.me/theorems/a585f028-e2a4-5e4b-8e3b-add8f3080316
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere analytic At segre lift baf4a02b7077: P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere analytic At segre lift baf4a02b7077 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere analytic At segre lift baf4a02b7077 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L49-L58

import Mathlib
import Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres
import Theorems.hex_f1.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_analyticAt_segre_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_analyticAt_segre_lift_baf4a02b7077 (x : M.Xc) (j : Fin M.atlas.n) {u : Fin e → ℂ}
    (hu : u ∈ (M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' modelU M x) :
    AnalyticAt ℂ (fun v => Ψ (segre (modelLift M x ((M.atlas.chart j).symm v)))) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelFibreSumAlmostEverywhere».«analyticAt_segre_lift» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_analyticAt_segre_lift_baf4a02b7077
