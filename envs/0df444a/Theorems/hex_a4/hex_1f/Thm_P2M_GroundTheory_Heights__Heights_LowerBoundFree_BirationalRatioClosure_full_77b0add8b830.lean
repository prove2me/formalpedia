-- Prove2me | Theorems.hex_a4.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_full_77b0add8b830
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_full_77b0add8b830
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:22:03.02109+00:00
-- url     : https://prove2.me/theorems/a41f925b-a614-4c7c-ad36-c14ba5fd48e4
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure full 77b0add8b830: P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure full 77b0add8b830
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure full 77b0add8b830 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Birational Ratio Closure full 77b0add8b830 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L49-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBirationalRatioClosure.lean#L49-L62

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_full_77b0add8b830 : BirationalRatioClosure.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BirationalRatioClosure».«full» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BirationalRatioClosure_full_77b0add8b830
