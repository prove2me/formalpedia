-- Prove2me | Theorems.hex_b3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_ref_deg_eq_d45e330d7934
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_ref_deg_eq_d45e330d7934
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:35:57.720167+00:00
-- url     : https://prove2.me/theorems/b36f6d67-9400-5049-9ec3-8b21be6fe29d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable ref deg eq d45e330d7934: P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable ref deg eq d45e330d7934
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable ref deg eq d45e330d7934 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Cusp Weight Integrable ref deg eq d45e330d7934 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L134-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L134-L135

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_ref_deg_eq_d45e330d7934 (X : ComponentSetting D O Lt) : X.S'.ref.a = X.S.ref.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«CuspWeightIntegrable».«ref_deg_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_ref_deg_eq_d45e330d7934
