-- Prove2me | Theorems.hex_63.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:36:16.010537+00:00
-- url     : https://prove2.me/theorems/636d33d6-f801-5398-a7d7-286099f4d13f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage is MGraded shift 8de855010c1d: P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage is MGraded shift 8de8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage is MGraded shift 8de855010c1d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage is MGraded shift 8de855010c1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L45-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L45-L54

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
omit [LinearOrder K] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d {𝓜 : (K → ℤ) → Submodule S M} (h : KH.IsMGraded S ι 𝓜) (c : K → ℤ) :
    KH.IsMGraded S ι (fun d => 𝓜 (d + c)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«H1VanishingDevissage».«isMGraded_shift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
