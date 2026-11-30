-- Prove2me | Theorems.hex_89.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_36e1e4052634
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_36e1e4052634
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:07:07.434489+00:00
-- url     : https://prove2.me/theorems/8993a4b1-18f1-5fbb-928b-40a9ab97601e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval 36e1e4052634: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval 36e1e405
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval 36e1e4052634 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Dehom Roots ring Hom aeval 36e1e4052634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFibreNormDehomRoots.lean#L80-L85

import Mathlib
import Definitions.hex_95.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormDehomRoots
import Definitions.hex_7a.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFormsGeneric
import Definitions.hex_50.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullSectionIntegral
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreNormDehomRoots
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_36e1e4052634 {A A' σ : Type*} [CommRing A] [CommRing A'] [Algebra ℤ A] [Algebra ℤ A'] (φ : A →+* A')
    (x : σ → A)
    (f : MvPolynomial σ ℤ) : φ (aeval x f) = aeval (fun p => φ (x p)) f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormDehomRoots».«ringHom_aeval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormDehomRoots_ringHom_aeval_36e1e4052634
