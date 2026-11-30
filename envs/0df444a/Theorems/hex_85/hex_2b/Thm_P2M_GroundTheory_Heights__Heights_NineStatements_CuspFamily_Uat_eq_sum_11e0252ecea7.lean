-- Prove2me | Theorems.hex_85.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_Uat_eq_sum_11e0252ecea7
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_Uat_eq_sum_11e0252ecea7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:26:20.977061+00:00
-- url     : https://prove2.me/theorems/852ba3a2-3c60-57c7-b69f-ef5e1c0baacf
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements Cusp Family Uat eq sum 11e0252ecea7: P2 M Ground Theory Heights  Heights Nine Statements Cusp Family Uat eq sum 11e0252ecea7
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements Cusp Family Uat eq sum 11e0252ecea7 construction uses the P2 M Ground Theory Heights  Heights Nine Statements Cusp Family Uat eq sum 11e0252ecea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/CuspFamily.lean#L165-L169

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
import Definitions.hex_c1.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CuspFamily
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
attribute [instance] CuspFamily.fintype CuspFamily.commRing CuspFamily.addCommGroup CuspFamily.module
open GroundTheory.Heights₂.Heights.NineStatements.CuspFamily
variable {D : ComponentData II Ψ K ι Ω E} (F : CuspFamily D)
open Classical

theorem P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_Uat_eq_sum_11e0252ecea7 (z : (Σ k, ι k) → ℂ) :
    F.Uat z = ∑ c, if F.comp z = c then (F.cusp c).cuspWeight z else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«CuspFamily».«Uat_eq_sum» := P2M_GroundTheory_Heights__Heights_NineStatements_CuspFamily_Uat_eq_sum_11e0252ecea7
