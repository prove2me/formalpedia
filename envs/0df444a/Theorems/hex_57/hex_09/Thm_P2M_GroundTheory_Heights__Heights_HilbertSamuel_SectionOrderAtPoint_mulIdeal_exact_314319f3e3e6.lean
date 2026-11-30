-- Prove2me | Theorems.hex_57.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_exact_314319f3e3e6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_exact_314319f3e3e6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:25:44.616761+00:00
-- url     : https://prove2.me/theorems/57090861-ac38-5295-9c00-ff6609bf46cf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal exact 314319f3e3e6: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal exact 314319
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal exact 314319f3e3e6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point mul Ideal exact 314319f3e3e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L50-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L50-L74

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_exact_314319f3e3e6 (W I : Ideal R) (f : R) :
    Function.Exact (mulIdeal W I f) (Submodule.factor (sup_mul_le W I f)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«mulIdeal_exact» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mulIdeal_exact_314319f3e3e6
