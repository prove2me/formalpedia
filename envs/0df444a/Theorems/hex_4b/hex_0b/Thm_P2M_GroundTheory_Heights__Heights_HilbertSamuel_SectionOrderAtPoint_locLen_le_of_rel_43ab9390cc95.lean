-- Prove2me | Theorems.hex_4b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:11.05061+00:00
-- url     : https://prove2.me/theorems/4b0baa23-7d20-528a-a139-64d2985d8500
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len le of rel 43ab9390cc95: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len le of rel 43
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len le of rel 43ab9390cc95 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point loc Len le of rel 43ab9390cc95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L159-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L159-L186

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95 {W : Ideal R} (hW : W.IsPrime) {a b u : R} (ha : a ∉ W) (hb : b ∉ W)
    (p : PrimeSpectrum R) (hWp : W ≤ p.asIdeal) (hu : u ∉ p.asIdeal) {n : ℕ} (c : ℕ → R)
    (hrel : u * a ^ n + ∑ j ∈ Finset.range n, c j * a ^ j * b ^ (n - j) ∈ W)
    (hfin : locLen (R ⧸ (W ⊔ Ideal.span {b})) p ≠ ⊤) :
    locLen (R ⧸ (W ⊔ Ideal.span {b})) p ≤ locLen (R ⧸ (W ⊔ Ideal.span {a})) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«locLen_le_of_rel» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95
