-- Prove2me | Theorems.hex_89.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:38:20.269423+00:00
-- url     : https://prove2.me/theorems/8907133a-2a61-4fec-84e8-a1e8a8f636f2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton iff e4b73b8f34d0: P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsi
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton iff e4b73b8f34d0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Hc subsingleton iff e4b73b8f34d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L19-L22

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0 (𝓜 : (K → ℤ) → Submodule S M) (c : K → ℤ) (n : ℕ) :
    Subsingleton (KH.cechHc ι 𝓜 c n) ↔ KH.cechZc ι 𝓜 c n ≤ KH.cechBc ι 𝓜 c n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«H1VanishingDevissage».«cechHc_subsingleton_iff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechHc_subsingleton_iff_e4b73b8f34d0
