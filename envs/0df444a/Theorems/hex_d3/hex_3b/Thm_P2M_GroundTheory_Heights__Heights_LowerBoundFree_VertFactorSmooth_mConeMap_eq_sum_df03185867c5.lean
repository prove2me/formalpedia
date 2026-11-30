-- Prove2me | Theorems.hex_d3.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_eq_sum_df03185867c5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_eq_sum_df03185867c5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:57.92213+00:00
-- url     : https://prove2.me/theorems/d33b935b-3677-53e8-8df4-d93e1a4bc0f5
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map eq sum df03185867c5: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map eq sum df0318
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map eq sum df03185867c5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Smooth m Cone Map eq sum df03185867c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorSmooth.lean#L60-L64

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
variable {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_eq_sum_df03185867c5 (y : (Σ k, ι k) → Ω) (u : MRing ι) :
    mConeMap y u = ∑ e ∈ u.support, monomial (mdeg e) (((coeff e u : ℤ) : Ω) * e.prod fun p n => y p ^ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorSmooth».«mConeMap_eq_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_eq_sum_df03185867c5
