-- Prove2me | Theorems.hex_83.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_mul_252f6041b1ae
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_mul_252f6041b1ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:04.011643+00:00
-- url     : https://prove2.me/theorems/83b23635-3547-5c1c-9a38-69d9448cddd0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog mul 252f6041b1ae: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart A
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog mul 252f6041b1ae construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Chart Act is Multi Homog mul 252f6041b1ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiHomogRename.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiHomogRename.lean#L14-L19

import Mathlib
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_ed.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiHomogRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowChartAct
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_mul_252f6041b1ae {f g : MRingOver S ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowChartAct».«isMultiHomog_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowChartAct_isMultiHomog_mul_252f6041b1ae
