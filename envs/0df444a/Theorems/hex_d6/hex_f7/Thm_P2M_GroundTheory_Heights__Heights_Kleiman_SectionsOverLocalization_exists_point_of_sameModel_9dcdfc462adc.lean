-- Prove2me | Theorems.hex_d6.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:45.992719+00:00
-- url     : https://prove2.me/theorems/d6f72395-f450-523e-913d-220ae2df66da
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists point of same Model 9dcdfc462adc: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists point of s
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists point of same Model 9dcdfc462adc construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists point of same Model 9dcdfc462adc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPointOfSameModel.lean#L54-L64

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
    {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (h : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y')
    {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (P : Ideal (chartRingOver S y c)) [hP : P.IsPrime] :
    ∃ c' : ∀ k, ι' k, (∀ k, y' ⟨k, c' k⟩ ≠ 0) ∧ ∃ P' : Ideal (chartRingOver S y' c'), P'.IsPrime ∧
      IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y c) P = IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S y' c') P' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_point_of_sameModel» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_point_of_sameModel_9dcdfc462adc
