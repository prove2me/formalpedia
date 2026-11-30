-- Prove2me | Theorems.hex_be.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_pow_ne_top_3cf4802133d8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_pow_ne_top_3cf4802133d8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:17.285424+00:00
-- url     : https://prove2.me/theorems/bea7ac5e-d8c2-5b06-9c6f-5fb0e73b8ef5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len pow ne top 3cf4802133d8: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len pow ne top
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len pow ne top 3cf4802133d8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len pow ne top 3cf4802133d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L83-L92

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
universe v
variable {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_pow_ne_top_3cf4802133d8 {W : Ideal R} (hW : W.IsPrime) {b : R} (hb : b ∉ W) (p : PrimeSpectrum R)
    (h : locLen (R ⧸ (W ⊔ Ideal.span {b})) p ≠ ⊤) (k : ℕ) :
    locLen (R ⧸ (W ⊔ Ideal.span {b ^ k})) p ≠ ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«locLen_pow_ne_top» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_pow_ne_top_3cf4802133d8
