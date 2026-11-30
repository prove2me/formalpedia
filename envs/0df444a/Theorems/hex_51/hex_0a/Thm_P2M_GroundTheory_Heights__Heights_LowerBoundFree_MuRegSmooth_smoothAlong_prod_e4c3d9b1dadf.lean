-- Prove2me | Theorems.hex_51.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_prod_e4c3d9b1dadf
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_prod_e4c3d9b1dadf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:36:00.936195+00:00
-- url     : https://prove2.me/theorems/510a008c-e7a1-5187-9d90-d93638477cce
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along prod e4c3d9b1dadf: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along prod e4c3d9b1dadf
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along prod e4c3d9b1dadf construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth smooth Along prod e4c3d9b1dadf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L31-L46

import Mathlib
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuRegSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_prod_e4c3d9b1dadf {S : Set ((Σ k, ι k) → ℂ)} {α : Type} (s : Finset α)
    {f : α → ((Σ k, ι k) → ℂ) → ℝ} (hf : ∀ p ∈ s, SmoothAlong S (f p)) :
    SmoothAlong S fun z => ∏ p ∈ s, f p z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuRegSmooth».«smoothAlong_prod» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_smoothAlong_prod_e4c3d9b1dadf
