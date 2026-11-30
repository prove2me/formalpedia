-- Prove2me | Theorems.hex_6c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_uFn_bound_07ee314078e0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_uFn_bound_07ee314078e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:39:42.267827+00:00
-- url     : https://prove2.me/theorems/6cbc838f-6b90-4e27-870c-17640b37c50a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable u Fn bound 07ee314078e0: P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable u Fn bound 07ee314078e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable u Fn bound 07ee314078e0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable u Fn bound 07ee314078e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L149-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L149-L172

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_uFn_bound_07ee314078e0 (X : ComponentSetting D O Lt) :
    ∃ C C' : ℝ, ∀ x ∈ X.S.R.Yo, |uFn X x| ≤ C + C' * Real.log (X.S.R.r x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«CuspWeightIntegrable».«uFn_bound» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_uFn_bound_07ee314078e0
