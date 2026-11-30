-- Prove2me | Theorems.hex_a9.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_yY_rename_xV_4f834309b8f4
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_yY_rename_xV_4f834309b8f4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:01.922565+00:00
-- url     : https://prove2.me/theorems/a99a9111-d6fb-4277-b8fb-0fbabe103b31
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map y Y rename x V 4f834309b8f4: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map y Y rename x V
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map y Y rename x V 4f834309b8f4 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data m Cone Map y Y rename x V 4f834309b8f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L50-L59

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.PlueckerData
variable {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_yY_rename_xV_4f834309b8f4 (f : MRing ι) :
    mConeMap Pl.yY (rename Pl.xV f) =
      rename (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1))) (MvPolynomial.map Pl.ofΩHom (mConeMap D.y f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerData».«mConeMap_yY_rename_xV» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_mConeMap_yY_rename_xV_4f834309b8f4
