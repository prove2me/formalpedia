-- Prove2me | Theorems.hex_67.hex_74.Thm_P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d
-- name    : P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:57.801214+00:00
-- url     : https://prove2.me/theorems/67744a6f-8fe9-5fe8-898d-cf5af6aede0c
-- title:
--   P2 M Ground Theory Heights  Heights Inter Centre Over W eq or eq of mem minimal Primes ba6b7c52d98d: P2 M Ground Theory Heights  Heights Inter Centre Over W eq or eq of mem minimal Primes ba6b7c52d98d
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Centre Over W eq or eq of mem minimal Primes ba6b7c52d98d construction uses the P2 M Ground Theory Heights  Heights Inter Centre Over W eq or eq of mem minimal Primes ba6b7c52d98d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L73-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PCentreOverW.lean#L73-L96

import Mathlib
import Definitions.hex_5a.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StCentreOverW
import Definitions.hex_9b.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogOfPullWeight
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PCentreOverW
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PullbackElimination
open GroundTheory.Heights₂.Heights.Inter.CentreOverW
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d {A : Type*} [CommRing A] [IsNoetherianRing A] {Q Y W : Ideal A}
    [Q.IsPrime] [Y.IsPrime] {s : A} (hW : W ∈ (Q ⊔ Ideal.span {s}).minimalPrimes) (hQY : Q ≤ Y) (hYW : Y ≤ W) :
    Y = Q ∨ Y = W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«CentreOverW».«eq_or_eq_of_mem_minimalPrimes» := P2M_GroundTheory_Heights__Heights_Inter_CentreOverW_eq_or_eq_of_mem_minimalPrimes_ba6b7c52d98d
