-- Prove2me | Theorems.hex_87.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMeets_baseCell_a790a56ce24c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMeets_baseCell_a790a56ce24c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:32:11.285312+00:00
-- url     : https://prove2.me/theorems/8731db78-3bf9-5ee4-bae8-04752f5c7005
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Meets base Cell a790a56ce24c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc C
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Meets base Cell a790a56ce24c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover cell Meets base Cell a790a56ce24c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L278-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L278-L290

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
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
variable [LinearOrder K] [∀ k, LinearOrder (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMeets_baseCell_a790a56ce24c (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) {I : ∀ k, Finset (ι k)} (hI : CellMeets y I) :
    CellMeets y (baseCell k₀ e J.1 I) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowLocCover».«cellMeets_baseCell» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMeets_baseCell_a790a56ce24c
