-- Prove2me | Theorems.hex_8d.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mdeg_apply_4e4836a224b0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mdeg_apply_4e4836a224b0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:34:59.836063+00:00
-- url     : https://prove2.me/theorems/8d20dfa8-3bf9-5b80-81fb-03de1f89bebb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth mdeg apply 4e4836a224b0: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth mdeg apply 4e4836a224b0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth mdeg apply 4e4836a224b0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth mdeg apply 4e4836a224b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L30-L38

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mdeg_apply_4e4836a224b0 (d : (Σ k, ι k) →₀ ℕ) (k : K) : mdeg d k = ∑ i, d ⟨k, i⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«mdeg_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mdeg_apply_4e4836a224b0
