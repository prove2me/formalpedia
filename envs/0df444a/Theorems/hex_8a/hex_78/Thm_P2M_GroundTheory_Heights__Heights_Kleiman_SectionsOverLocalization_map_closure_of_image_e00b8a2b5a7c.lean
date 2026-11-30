-- Prove2me | Theorems.hex_8a.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_closure_of_image_e00b8a2b5a7c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_closure_of_image_e00b8a2b5a7c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:43:48.939311+00:00
-- url     : https://prove2.me/theorems/8a78b2e6-0977-46cf-99d6-395fe82f0860
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map closure of image e00b8a2b5a7c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map closure of image e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map closure of image e00b8a2b5a7c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization map closure of image e00b8a2b5a7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L81-L83

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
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
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)
variable {S : Type*} [CommRing S] {L L' : Type*} [Field L] [Field L'] [Algebra S L] [Algebra S L']

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_closure_of_image_e00b8a2b5a7c (φ : L ≃ₐ[S] L') {X : Set L} {Y : Set L'} (h : φ '' X = Y) :
    (Subring.closure X).map (φ : L →+* L') = Subring.closure Y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«map_closure_of_image» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_map_closure_of_image_e00b8a2b5a7c
