-- Prove2me | Theorems.hex_67.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_forget_flagPrime_60e3c92a72f7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_forget_flagPrime_60e3c92a72f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:54.761063+00:00
-- url     : https://prove2.me/theorems/6760e5db-50fe-5417-8756-42d8a006917f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data image Z forget flag Prime 60e3c92a72f7: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data image Z forget flag Prime
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data image Z forget flag Prime 60e3c92a72f7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data image Z forget flag Prime 60e3c92a72f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L98-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L98-L105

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
variable {H : HodgeData D} (B : AdaptedBasis H)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_forget_flagPrime_60e3c92a72f7 : imageZ Pl.xV (Pl.flagPrime B) = mCoordIdeal D.y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerData».«imageZ_forget_flagPrime» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_forget_flagPrime_60e3c92a72f7
