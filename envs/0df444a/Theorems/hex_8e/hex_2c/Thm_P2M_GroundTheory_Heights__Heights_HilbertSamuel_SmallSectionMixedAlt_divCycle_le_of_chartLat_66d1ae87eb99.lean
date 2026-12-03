-- Prove2me | Theorems.hex_8e.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:19:07.96243+00:00
-- url     : https://prove2.me/theorems/8e2c4712-4e06-507c-9ecd-ea74c6cdd2ed
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle le of chart Lat 66d1ae87eb99: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle le of chart Lat 66d1ae87eb99 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Section Mixed Alt div Cycle le of chart Lat 66d1ae87eb99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L206-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSmallSectionMixed.lean#L206-L257

import Mathlib
import Definitions.hex_93.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionMixed
import Definitions.hex_cc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BirationalYPt
import Definitions.hex_57.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftNefBig
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c1.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionMixed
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionMixedAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99 {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} (hP : (mCoordIdeal y).IsPrime)
    {a : K → ℤ} {n : ℕ} {s : Ω} (hs : s ∈ chartLat y a n) (hs0 : s ≠ 0) {f g : MRing ι} {α β : K → ℕ}
    (hf : IsMultiHomog f α) (hg : IsMultiHomog g β) (hαβ : ∀ k, (α k : ℤ) = β k + n * a k)
    (hfg : aeval y f = s * aeval y g) (hg0 : aeval y g ≠ 0) :
    divCycle (mCoordIdeal y) g ≤ divCycle (mCoordIdeal y) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallSectionMixedAlt».«divCycle_le_of_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionMixedAlt_divCycle_le_of_chartLat_66d1ae87eb99
