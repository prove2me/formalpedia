-- Prove2me | Theorems.hex_b4.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_update_insert_ac05cfa7093a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_update_insert_ac05cfa7093a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:35:05.74525+00:00
-- url     : https://prove2.me/theorems/b4d9396f-46c5-5a7d-82a4-9c60bd56ab6b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover mem update insert ac05cfa7093a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cove
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover mem update insert ac05cfa7093a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Loc Cover mem update insert ac05cfa7093a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalNeZeroOfMemCellMon.lean#L235-L244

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_update_insert_ac05cfa7093a {I : ∀ k, Finset (ι k)} {k : K} {i : ι k} {k' : K} {i' : ι k'}
    (h : i' ∈ Function.update I k (insert i (I k)) k') : (⟨k', i'⟩ : Σ k, ι k) = ⟨k, i⟩ ∨ i' ∈ I k' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowLocCover».«mem_update_insert» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_update_insert_ac05cfa7093a
