-- Prove2me | Theorems.hex_c7.hex_20.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_spanFinrank_le_length_a61fd832b6ae
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_spanFinrank_le_length_a61fd832b6ae
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:05:58.742621+00:00
-- url     : https://prove2.me/theorems/c720c91c-6181-528a-b946-9a529c1d5539
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded span Finrank le length a61fd832b6ae: P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded span Finrank le l
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded span Finrank le length a61fd832b6ae construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded span Finrank le length a61fd832b6ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L30-L38

import Mathlib
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_ea.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPowSpanFinrankBounded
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
open IsLocalRing Module
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_spanFinrank_le_length_a61fd832b6ae {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (N : Ideal A) {x : A} (hx : x ∈ maximalIdeal A) :
    (N.spanFinrank : ℕ∞) ≤ length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PowSpanFinrankBounded».«spanFinrank_le_length» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_spanFinrank_le_length_a61fd832b6ae
