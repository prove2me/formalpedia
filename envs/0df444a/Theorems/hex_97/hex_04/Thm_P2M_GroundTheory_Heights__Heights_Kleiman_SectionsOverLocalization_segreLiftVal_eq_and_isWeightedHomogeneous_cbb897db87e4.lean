-- Prove2me | Theorems.hex_97.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:42.672711+00:00
-- url     : https://prove2.me/theorems/9704cc0c-0991-5c8b-b00f-f798101c3b6a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq and is Weighted Homogeneous cbb897db87e4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localizatio
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq and is Weighted Homogeneous cbb897db87e4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Lift Val eq and is Weighted Homogeneous cbb897db87e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftValEqAndIsWeightedHomogeneous.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreLiftValEqAndIsWeightedHomogeneous.lean#L33-L58

import Mathlib
import Definitions.hex_57.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailBis
import Definitions.hex_ca.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftValEqAndIsWeightedHomogeneous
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime blockWeight)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4 (W : Ideal (MRing ι F)) (v : Σ d, segreIdx ι d) :
    segreLiftVal ι F W v = Polynomial.C (Ideal.Quotient.mk W (segreSubstVal v)) *
        Polynomial.X ^ (blockWeight (segreIdx ι) v (Sum.inl ())) ∧
      IsWeightedHomogeneous (blockWeight ι) (segreSubstVal (F := F) v)
        (segreDeg (blockWeight (segreIdx ι) v)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreLiftVal_eq_and_isWeightedHomogeneous» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftVal_eq_and_isWeightedHomogeneous_cbb897db87e4
