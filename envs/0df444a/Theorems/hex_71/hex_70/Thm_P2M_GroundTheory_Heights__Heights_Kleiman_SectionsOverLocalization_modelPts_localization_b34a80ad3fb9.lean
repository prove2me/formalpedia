-- Prove2me | Theorems.hex_71.hex_70.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_localization_b34a80ad3fb9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_localization_b34a80ad3fb9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:10.67372+00:00
-- url     : https://prove2.me/theorems/7170dd4c-28cd-4ca1-a462-e92035e9fba2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts localization b34a80ad3fb9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts localizatio
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts localization b34a80ad3fb9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts localization b34a80ad3fb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L127-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L127-L153

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
variable {K : Type} {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_localization_b34a80ad3fb9 (y : (Σ k, ι k) → Ω) :
    modelPts S' y = {z | z ∈ modelPts S y ∧ ∀ m ∈ M, (algebraMap S Ω m)⁻¹ ∈ z} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«modelPts_localization» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_localization_b34a80ad3fb9
