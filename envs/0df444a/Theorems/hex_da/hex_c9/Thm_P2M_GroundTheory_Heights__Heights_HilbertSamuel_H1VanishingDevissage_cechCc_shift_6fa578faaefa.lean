-- Prove2me | Theorems.hex_da.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechCc_shift_6fa578faaefa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechCc_shift_6fa578faaefa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:14:45.517362+00:00
-- url     : https://prove2.me/theorems/dac93561-6108-551c-ac74-9dc3a340ee92
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Cc shift 6fa578faaefa: P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Cc shift 6fa578faae
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Cc shift 6fa578faaefa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel H1 Vanishing Devissage cech Cc shift 6fa578faaefa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CechHcSubsingletonOfBij.lean#L34-L36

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechCc_shift_6fa578faaefa (𝓜 : (K → ℤ) → Submodule S M) (c x : K → ℤ) (n : ℕ) :
    KH.cechCc ι (fun d => 𝓜 (d + c)) x n = KH.cechCc ι 𝓜 (x + c) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«H1VanishingDevissage».«cechCc_shift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_cechCc_shift_6fa578faaefa
