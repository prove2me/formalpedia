-- Prove2me | Theorems.hex_94.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_coordProd_32a433adcbac
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_coordProd_32a433adcbac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:08.293025+00:00
-- url     : https://prove2.me/theorems/944db89e-2b78-587b-abd7-9ec05bd6c867
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog coord Prod 32a433adcbac: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog coord Prod 32a433adcbac construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog coord Prod 32a433adcbac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L70-L78

import Mathlib
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_f5.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormOfMemChartRingOver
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_coordProd_32a433adcbac (c : ∀ k, ι k) (d : K → ℕ) :
    IsMultiHomog (∏ k, (X ⟨k, c k⟩ : MRingOver S ι) ^ d k) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSub».«isMultiHomog_coordProd» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_coordProd_32a433adcbac
