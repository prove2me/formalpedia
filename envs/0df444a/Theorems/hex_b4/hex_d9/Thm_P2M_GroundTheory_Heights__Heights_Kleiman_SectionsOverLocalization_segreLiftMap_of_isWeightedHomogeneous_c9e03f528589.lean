-- Prove2me | Theorems.hex_b4.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isWeightedHomogeneous_c9e03f528589
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isWeightedHomogeneous_c9e03f528589
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:15.8189+00:00
-- url     : https://prove2.me/theorems/b4d984b7-6bb3-51b1-84cb-823b46dad6f1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of is Weighted Homogeneous c9e03f528589: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization se
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of is Weighted Homogeneous c9e03f528589 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Map of is Weighted Homogeneous c9e03f528589 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreInclWeightedHomogeneousComponent.lean#L85-L94

import Mathlib
import Definitions.hex_f9.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideLast
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isWeightedHomogeneous_c9e03f528589 (W : Ideal (MRing ι F)) {f : MRing (segreIdx ι) F}
    {e : Unit ⊕ K → ℕ} (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight (segreIdx ι)) f e) :
    ∃ a, segreLiftMap ι F W f = Polynomial.X ^ e (Sum.inl ()) * Polynomial.C a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftMap_of_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_of_isWeightedHomogeneous_c9e03f528589
