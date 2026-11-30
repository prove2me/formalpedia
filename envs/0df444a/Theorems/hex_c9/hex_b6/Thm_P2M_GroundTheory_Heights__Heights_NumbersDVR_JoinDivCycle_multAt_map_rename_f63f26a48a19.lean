-- Prove2me | Theorems.hex_c9.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_multAt_map_rename_f63f26a48a19
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_multAt_map_rename_f63f26a48a19
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:59:01.004809+00:00
-- url     : https://prove2.me/theorems/c9b655d3-39e5-4355-ac0f-899e6b1c3f40
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Join Div Cycle mult At map rename f63f26a48a19: P2 M Ground Theory Heights  Heights Numbers DVR Join Div Cycle mult At map rename f63f26a48a19
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Join Div Cycle mult At map rename f63f26a48a19 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Join Div Cycle mult At map rename f63f26a48a19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PJoinDivCycle.lean#L130-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PJoinDivCycle.lean#L130-L155

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsJoinDivCycle
import Definitions.hex_58.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPolynomialLocalizedLength
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_7b.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PJoinDivCycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (ptIdx liftVar)
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.JoinDivCycle
variable {R : Type} [CommRing R] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
local notation "ψ" => joinPolyEquiv (R := R) (ι := ι)
local notation "ε" => rename (R := R) (liftVar (ι := ι) ptIdx)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_multAt_map_rename_f63f26a48a19 (P Q : Ideal (MRing ι R)) [Q.IsPrime] (hPQ : P ≤ Q) (f : MRing ι R) :
    ReciprocityTheory.ChartRestriction.G.Geo.multAt (P.map ε ⊔ Ideal.span {ε f}) (Q.map ε) =
      ReciprocityTheory.ChartRestriction.G.Geo.multAt (P ⊔ Ideal.span {f}) Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«JoinDivCycle».«multAt_map_rename» := P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_multAt_map_rename_f63f26a48a19
