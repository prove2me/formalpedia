-- Prove2me | Theorems.hex_72.hex_84.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_locSub_570f2eb4439c
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_locSub_570f2eb4439c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:14.910954+00:00
-- url     : https://prove2.me/theorems/72847a36-3eb3-52e9-bb67-dea9ad31bbfa
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart mem loc Sub 570f2eb4439c: P2 M Ground Theory Heights  Heights Vertical Point Chart mem loc Sub 570f2eb4439c
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart mem loc Sub 570f2eb4439c construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart mem loc Sub 570f2eb4439c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L241-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L241-L243

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_locSub_570f2eb4439c {y : (Σ _ : Unit, T) → K'} {m : Ideal (curveRing y)} {hm : m.IsPrime} {r : K'} :
    r ∈ locSub y m hm ↔ ∃ a b : curveRing y, b ∉ m ∧ (b : K') * r = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«mem_locSub» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_locSub_570f2eb4439c
