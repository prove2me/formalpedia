-- Prove2me | Theorems.hex_b7.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:53.341277+00:00
-- url     : https://prove2.me/theorems/b79ce65d-5948-44d1-b773-930ec6e1bf49
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization incl Hom d57d1f9cdc04: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization inc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization incl Hom d57d1f9cdc04 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Localization incl Hom d57d1f9cdc04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L98-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PModelWithBaseLoc.lean#L98-L117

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04 (A : Subalgebra S Ω) (A' : Subalgebra S' Ω) (hle : ∀ a ∈ A, a ∈ A')
    (hden : ∀ a ∈ A', ∃ m ∈ M, algebraMap S Ω m * a ∈ A) :
    letI := (inclHom A A' hle).toAlgebra
    IsLocalization (M.map (algebraMap S A)) A' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isLocalization_inclHom» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04
