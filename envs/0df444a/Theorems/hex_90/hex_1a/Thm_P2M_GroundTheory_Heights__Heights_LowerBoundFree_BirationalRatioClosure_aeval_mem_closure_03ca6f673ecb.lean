-- Prove2me | Theorems.hex_90.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_mem_closure_03ca6f673ecb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_mem_closure_03ca6f673ecb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:34.549189+00:00
-- url     : https://prove2.me/theorems/901a8377-132d-45ba-bbac-34fcf94c5637
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval mem closure 03ca6f673ecb: P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval mem cl
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval mem closure 03ca6f673ecb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure aeval mem closure 03ca6f673ecb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L36-L47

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_mem_closure_03ca6f673ecb (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (g : MRing ι) :
    aeval (fun p ↦ y p / y ⟨p.1, c p.1⟩) g ∈ Subfield.closure (coneRatios y c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BirationalRatioClosure».«aeval_mem_closure» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_aeval_mem_closure_03ca6f673ecb
