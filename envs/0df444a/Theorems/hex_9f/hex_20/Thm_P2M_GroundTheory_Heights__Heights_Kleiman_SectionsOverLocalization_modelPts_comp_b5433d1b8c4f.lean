-- Prove2me | Theorems.hex_9f.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:35.162206+00:00
-- url     : https://prove2.me/theorems/9f20d6f8-9b74-5383-8c57-7cdcd10b3218
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts comp b5433d1b8c4f: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts comp b5433d1b8c4f
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts comp b5433d1b8c4f construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts comp b5433d1b8c4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L54-L66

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f {K : Type} {ι : K → Type} (φ : L ≃ₐ[S] L') (v : (Σ k, ι k) → L) :
    modelPts S (fun q => φ (v q)) = Subring.map (φ : L →+* L') '' modelPts S v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«modelPts_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_comp_b5433d1b8c4f
