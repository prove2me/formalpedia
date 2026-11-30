-- Prove2me | Theorems.hex_72.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_cuspWeight_eq_4817c4f5b205
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_cuspWeight_eq_4817c4f5b205
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:36:08.701014+00:00
-- url     : https://prove2.me/theorems/72cc44a1-f20b-51c0-a44e-8c2bcdfcfa01
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable cusp Weight eq 4817c4f5b205: P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable cusp Weight eq 4817
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable cusp Weight eq 4817c4f5b205 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable cusp Weight eq 4817c4f5b205 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L176-L187

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {d : ℕ}
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open Classical

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_cuspWeight_eq_4817c4f5b205 (X : ComponentSetting D O Lt) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y))
    (hzb : z ∉ D.Bd) (hY : X.M.proj z ∈ X.S.R.Yo) : X.Cd.cuspWeight z / 2 = uFn X (X.M.proj z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«CuspWeightIntegrable».«cuspWeight_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_cuspWeight_eq_4817c4f5b205
