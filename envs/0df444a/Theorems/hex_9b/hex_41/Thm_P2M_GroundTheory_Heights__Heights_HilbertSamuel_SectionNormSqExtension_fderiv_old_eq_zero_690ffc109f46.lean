-- Prove2me | Theorems.hex_9b.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:09.823145+00:00
-- url     : https://prove2.me/theorems/9b4106cd-60b0-54b3-92e9-712cb40aaf64
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv old eq zero 690ffc109f46: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv old eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv old eq zero 690ffc109f46 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension fderiv old eq zero 690ffc109f46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L226-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L226-L238

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46 {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {z w : (Σ k, addIdx ι N k) → ℂ}
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) {F : MRing ι}
    (hF : F ∈ mCoordIdeal y) :
    fderiv ℂ (fun x => eval x (map (Int.castRingHom ℂ) F)) (basePart₂ z) (basePart₂ w) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«fderiv_old_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_fderiv_old_eq_zero_690ffc109f46
