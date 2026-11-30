-- Prove2me | Theorems.hex_d4.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_exists_ne_zero_mem_maximalIdeal_a303f651bad2
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_exists_ne_zero_mem_maximalIdeal_a303f651bad2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:03:36.136698+00:00
-- url     : https://prove2.me/theorems/d4fae515-d88d-5002-b125-cb65aefa9cb2
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded exists ne zero mem maximal Ideal a303f651bad2: P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded exists
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded exists ne zero mem maximal Ideal a303f651bad2 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pow Span Finrank Bounded exists ne zero mem maximal Ideal a303f651bad2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPowSpanFinrankBounded.lean#L12-L18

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_exists_ne_zero_mem_maximalIdeal_a303f651bad2 {A : Type*} [CommRing A] [IsLocalRing A]
    (h : ringKrullDim A = 1) : ∃ x ∈ maximalIdeal A, x ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PowSpanFinrankBounded».«exists_ne_zero_mem_maximalIdeal» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PowSpanFinrankBounded_exists_ne_zero_mem_maximalIdeal_a303f651bad2
