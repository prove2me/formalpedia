-- Prove2me | Theorems.hex_9d.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_of_bij_c8c458268456
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_of_bij_c8c458268456
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:21:37.380466+00:00
-- url     : https://prove2.me/theorems/9de5920a-b64a-57f7-a498-dabb1d17dd94
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton of bij c8c458268456: P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc su
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton of bij c8c458268456 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton of bij c8c458268456 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L56-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L56-L75

import Mathlib
import Definitions.hex_24.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsTail
import Definitions.hex_4a.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PQuotPartGraded
import Definitions.hex_9c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_H1VanishGeneratedOfLocalizedSubsingleton
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.H1VanishingDevissage
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_of_bij_c8c458268456 (hSES : KH.CechSESStatement)
    {A B : Type} [AddCommGroup A] [Module (MRingOver S ι) A] [Module S A] [IsScalarTower S (MRingOver S ι) A]
    [AddCommGroup B] [Module (MRingOver S ι) B] [Module S B] [IsScalarTower S (MRingOver S ι) B]
    (𝓐 : (K → ℤ) → Submodule S A) (𝓑 : (K → ℤ) → Submodule S B) (g : A →ₗ[MRingOver S ι] B)
    (hA : KH.IsMGraded S ι 𝓐) (hB : KH.IsMGraded S ι 𝓑) (hg : KH.IsMGradedMap S ι 𝓐 𝓑 g)
    (hinj : Function.Injective g) (hsurj : Function.Surjective g) (c : K → ℤ) (n : ℕ)
    (h : Subsingleton (KH.cechHc ι 𝓐 c n)) : Subsingleton (KH.cechHc ι 𝓑 c n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«H1VanishingDevissage».«cechHc_subsingleton_of_bij» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_of_bij_c8c458268456
