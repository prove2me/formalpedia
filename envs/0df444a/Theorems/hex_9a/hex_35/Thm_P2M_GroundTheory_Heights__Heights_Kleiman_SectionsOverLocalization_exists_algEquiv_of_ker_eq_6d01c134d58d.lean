-- Prove2me | Theorems.hex_9a.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_algEquiv_of_ker_eq_6d01c134d58d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_algEquiv_of_ker_eq_6d01c134d58d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:42:35.161496+00:00
-- url     : https://prove2.me/theorems/9a35a48d-af97-5c21-aefe-d768c3974e76
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists alg Equiv of ker eq 6d01c134d58d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists alg Equiv
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists alg Equiv of ker eq 6d01c134d58d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists alg Equiv of ker eq 6d01c134d58d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L68-L79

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_algEquiv_of_ker_eq_6d01c134d58d {R : Type*} [CommRing R] (r : R →+* L) (r' : R →+* L')
    (hr : Function.Surjective r) (hr' : Function.Surjective r') (hker : RingHom.ker r = RingHom.ker r')
    (hS : ∀ s : S, ∃ u, r u = algebraMap S L s ∧ r' u = algebraMap S L' s) :
    ∃ φ : L ≃ₐ[S] L', ∀ u, φ (r u) = r' u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_algEquiv_of_ker_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_algEquiv_of_ker_eq_6d01c134d58d
