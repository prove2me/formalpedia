-- Prove2me | Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartEquiv_coe_440f422d18c8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartEquiv_coe_440f422d18c8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:27.571042+00:00
-- url     : https://prove2.me/theorems/7c47fb5a-0c43-5da0-8906-4b38abd7904c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Equiv coe 440f422d18c8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Equiv coe 440f422d18c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Equiv coe 440f422d18c8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Equiv coe 440f422d18c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L50-L52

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartEquiv_coe_440f422d18c8 {K : Type} {ι : K → Type} (φ : L ≃ₐ[S] L') (v : (Σ k, ι k) → L) (c : ∀ k, ι k)
    (a : chartRingOver S v c) : (chartEquiv φ v c a : L') = φ a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartEquiv_coe» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartEquiv_coe_440f422d18c8
