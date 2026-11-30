-- Prove2me | Theorems.hex_b4.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_prod_7feb3900442e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_prod_7feb3900442e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:56:03.149288+00:00
-- url     : https://prove2.me/theorems/b4d1cf3a-4ba0-5b5f-8bb6-3035d07c7af9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog prod 7feb3900442e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog prod 7feb3900442e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub is Multi Homog prod 7feb3900442e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L60-L68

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
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_prod_7feb3900442e {β : Type} (s : Finset β) (f : β → MRingOver S ι) (a : β → K → ℕ)
    (h : ∀ b ∈ s, IsMultiHomog (f b) (a b)) : IsMultiHomog (∏ b ∈ s, f b) (∑ b ∈ s, a b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSub».«isMultiHomog_prod» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_isMultiHomog_prod_7feb3900442e
