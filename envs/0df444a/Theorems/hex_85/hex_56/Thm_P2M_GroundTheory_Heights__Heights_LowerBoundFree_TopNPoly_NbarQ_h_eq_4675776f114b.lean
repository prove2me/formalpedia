-- Prove2me | Theorems.hex_85.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_NbarQ_h_eq_4675776f114b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_NbarQ_h_eq_4675776f114b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:25:29.270131+00:00
-- url     : https://prove2.me/theorems/8556e504-1e20-5d2a-bee7-cc42d3afb4e6
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly Nbar Q h eq 4675776f114b: P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly Nbar Q h eq 4675776f114b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly Nbar Q h eq 4675776f114b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Top NPoly Nbar Q h eq 4675776f114b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L71-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTopNPoly.lean#L71-L106

import Mathlib
import Definitions.hex_70.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTopNPoly
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_3d.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChangeOfModel
import Definitions.hex_75.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZCombExpand
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.TopNPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_NbarQ_h_eq_4675776f114b (hV : VertFactorPos.Statement) (X : ComponentSetting D O Lt) (B q : ℕ) (t : ℝ)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    (X.NbarQ B 1 q t).h z = (muReg X.H X.S B t).h z ^ q * D.A'.h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TopNPoly».«NbarQ_h_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TopNPoly_NbarQ_h_eq_4675776f114b
