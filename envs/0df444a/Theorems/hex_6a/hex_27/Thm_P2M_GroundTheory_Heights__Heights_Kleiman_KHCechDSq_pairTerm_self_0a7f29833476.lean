-- Prove2me | Theorems.hex_6a.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:17.337644+00:00
-- url     : https://prove2.me/theorems/6a27b592-a537-4a24-9b3e-f69d31456dcf
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq pair Term self 0a7f29833476: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq pair Term self 0a7f29833476
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq pair Term self 0a7f29833476 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq pair Term self 0a7f29833476 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L195-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L195-L203

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable (S : Type) [CommRing S] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476 (n : ℕ) (φ : KH.CechC S ι M n) (I : ∀ k, Finset (ι k))
    (hI : (∀ l, (I l).Nonempty) ∧ ∑ l, ((I l).card - 1) = n + 1 + 1) {p : Σ k, ι k}
    (hp : p ∈ Finset.univ.sigma I) : pairTerm S M n φ I p p = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«pairTerm_self» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_pairTerm_self_0a7f29833476
