-- Prove2me | Theorems.hex_6c.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_lift_mem_f420f9a7d758
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_lift_mem_f420f9a7d758
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:10:11.722491+00:00
-- url     : https://prove2.me/theorems/6c7d5c48-9baf-4b3a-9113-afaeef894b9a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere lift mem f420f9a7d758: P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere lif
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere lift mem f420f9a7d758 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere lift mem f420f9a7d758 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L18-L19

import Mathlib
import Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_lift_mem_f420f9a7d758 (x : M.Xc) : modelLift M x x ∈ mcPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelFibreSumAlmostEverywhere».«lift_mem» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_lift_mem_f420f9a7d758
