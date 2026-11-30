-- Prove2me | Theorems.hex_48.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_sub_52570030b3a6
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_sub_52570030b3a6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:10.933131+00:00
-- url     : https://prove2.me/theorems/48dd08cc-2ce0-511c-b5bc-060479a9e99b
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Chart form sub 52570030b3a6: P2 M Ground Theory Heights  Heights Vertical Point Chart form sub 52570030b3a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Chart form sub 52570030b3a6 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Chart form sub 52570030b3a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointChart.lean#L44-L50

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_sub_52570030b3a6 {f g : MRing (fun _ : Unit => T)} {a : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (hg : IsMultiHomog g (fun _ => a)) : IsMultiHomog (f - g) (fun _ => a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointChart».«form_sub» := P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_sub_52570030b3a6
