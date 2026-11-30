-- Prove2me | Theorems.hex_51.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_multAt_eq_of_mul_d231b01d55f1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_multAt_eq_of_mul_d231b01d55f1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:29.596528+00:00
-- url     : https://prove2.me/theorems/51eeb719-d03b-5c07-919b-5c826672e504
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mult At eq of mul d231b01d55f1: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mult At eq of mul d231b01d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mult At eq of mul d231b01d55f1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Horiz Div mult At eq of mul d231b01d55f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockHorizDiv.lean#L45-L57

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_multAt_eq_of_mul_d231b01d55f1 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
    (W : Ideal (MRingOver R ι)) [W.IsPrime] {J₁ J₂ : Ideal (MRingOver R ι)} {t₁ t₂ : MRingOver R ι} (h₁ : t₁ ∉ W)
    (h₂ : t₂ ∉ W) (hJ₁ : ∀ a ∈ J₂, t₁ * a ∈ J₁) (hJ₂ : ∀ a ∈ J₁, t₂ * a ∈ J₂) : multAt J₁ W = multAt J₂ W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockHorizDiv».«multAt_eq_of_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_multAt_eq_of_mul_d231b01d55f1
