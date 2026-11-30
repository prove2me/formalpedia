-- Prove2me | Theorems.hex_52.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:57:16.259858+00:00
-- url     : https://prove2.me/theorems/523e958b-ea9d-5383-a2a2-40958bc2f5d6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over le 86300bb3dec1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over le 86300b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over le 86300bb3dec1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring Over le 86300bb3dec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L121-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L121-L125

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    ∀ a ∈ chartRingOver S y c, a ∈ chartRingOver S' y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRingOver_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1
