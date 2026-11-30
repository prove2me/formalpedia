-- Prove2me | Theorems.hex_67.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_split_573d3cfa5cf3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_split_573d3cfa5cf3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:32:14.0559+00:00
-- url     : https://prove2.me/theorems/67166d27-46eb-5b4c-b25e-51ec7d400668
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Mon split 573d3cfa5cf3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Mon split 573d3cfa5cf3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Mon split 573d3cfa5cf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L52-L66

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_split_573d3cfa5cf3 {B B' : ∀ k, Finset (ι k)} {p : Σ k, ι k}
    (hB : ∀ k (i : ι k), i ∈ B' k → (⟨k, i⟩ : Σ k, ι k) = p ∨ i ∈ B k) {t : MRingOver S ι}
    (ht : t ∈ cellMon S B') : ∃ s : ℕ, ∃ t' ∈ cellMon S B, t = X p ^ s * t' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowLocCover».«cellMon_split» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMon_split_573d3cfa5cf3
