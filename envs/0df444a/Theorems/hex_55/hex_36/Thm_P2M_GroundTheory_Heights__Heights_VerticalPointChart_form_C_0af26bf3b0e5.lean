-- Prove2me | Theorems.hex_55.hex_36.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_C_0af26bf3b0e5
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_C_0af26bf3b0e5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:11.663266+00:00
-- url     : https://prove2.me/theorems/55368986-780b-53e1-b1ae-267e66ae5073
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart form C 0af26bf3b0e5: P2 M Ground Theory Heights  Heights Vertical Point Chart form C 0af26bf3b0e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart form C 0af26bf3b0e5 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart form C 0af26bf3b0e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L56-L62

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_C_0af26bf3b0e5 (n : ℤ) : IsMultiHomog (C n : MRing (fun _ : Unit => T)) (fun _ => 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«form_C» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_C_0af26bf3b0e5
