-- Prove2me | Theorems.hex_52.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_eq_prod_mul_6bdcccb158b0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_eq_prod_mul_6bdcccb158b0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:24.773359+00:00
-- url     : https://prove2.me/theorems/528a130b-e751-4e7e-bee2-9354af45c9c3
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval eq prod mul 6bdcccb158b0: P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval eq pro
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval eq prod mul 6bdcccb158b0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval eq prod mul 6bdcccb158b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L15-L32

import Mathlib
import Definitions.hex_29.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBirationalRatioClosure
import Definitions.hex_3e.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBirationalRatioClosure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.LowerBoundFree.BirationalRatioClosure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_eq_prod_mul_6bdcccb158b0 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {g : MRing ι} {d : K → ℕ} (hg : IsMultiHomog g d) :
    aeval y g = (∏ k, y ⟨k, c k⟩ ^ d k) * aeval (fun p ↦ y p / y ⟨p.1, c p.1⟩) g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BirationalRatioClosure».«aeval_eq_prod_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_eq_prod_mul_6bdcccb158b0
