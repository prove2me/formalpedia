-- Prove2me | Theorems.hex_ad.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_chart_le_locSub_a6de5b06fc05
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_chart_le_locSub_a6de5b06fc05
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:41.691441+00:00
-- url     : https://prove2.me/theorems/adbcd0fc-96da-5263-820a-a0eece6fd43f
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart chart le loc Sub a6de5b06fc05: P2 M Ground Theory Heights  Heights Vertical Point Chart chart le loc Sub a6de5b06fc05
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart chart le loc Sub a6de5b06fc05 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart chart le loc Sub a6de5b06fc05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L247-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L247-L259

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_chart_le_locSub_a6de5b06fc05 (y : (Σ _ : Unit, T) → K') (m : Ideal (curveRing y)) (hm : m.IsPrime) (t : T)
    (h : ∀ u : T, y ⟨(), u⟩ / y ⟨(), t⟩ ∈ locSub y m hm) {r : K'} (hr : r ∈ chartRingZ y (fun _ => t)) :
    r ∈ locSub y m hm := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«chart_le_locSub» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_chart_le_locSub_a6de5b06fc05
