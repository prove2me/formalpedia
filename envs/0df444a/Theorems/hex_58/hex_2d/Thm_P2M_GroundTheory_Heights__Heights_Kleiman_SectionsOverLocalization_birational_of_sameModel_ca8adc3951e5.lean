-- Prove2me | Theorems.hex_58.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:40.04823+00:00
-- url     : https://prove2.me/theorems/582dbeb9-3c67-5bb2-897d-9dd3fec06b77
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization birational of same Model ca8adc3951e5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization birational of same
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization birational of same Model ca8adc3951e5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization birational of same Model ca8adc3951e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L66-L75

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5 {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    (hb : IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y') : IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«birational_of_sameModel» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_birational_of_sameModel_ca8adc3951e5
