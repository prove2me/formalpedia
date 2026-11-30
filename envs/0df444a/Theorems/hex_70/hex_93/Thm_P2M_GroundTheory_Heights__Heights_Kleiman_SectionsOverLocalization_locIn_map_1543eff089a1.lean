-- Prove2me | Theorems.hex_70.hex_93.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_map_1543eff089a1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_map_1543eff089a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:15.183875+00:00
-- url     : https://prove2.me/theorems/7093b56f-af9b-5aca-9734-f3c9b8044d3b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In map 1543eff089a1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In map 1543eff089a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In map 1543eff089a1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc In map 1543eff089a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L23-L36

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_map_1543eff089a1 (φ : L ≃ₐ[S] L') (A : Subalgebra S L) (B : Subalgebra S L') (e : A ≃ₐ[S] B)
    (he : ∀ a, (e a : L') = φ a) (p : Ideal A) (P : Ideal B) (hpP : ∀ a, a ∈ p ↔ e a ∈ P) :
    (locIn A p).map (φ : L →+* L') = locIn B P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locIn_map» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_map_1543eff089a1
