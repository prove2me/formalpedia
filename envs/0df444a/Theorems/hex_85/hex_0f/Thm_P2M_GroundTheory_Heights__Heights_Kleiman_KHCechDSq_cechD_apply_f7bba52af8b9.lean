-- Prove2me | Theorems.hex_85.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:24.188618+00:00
-- url     : https://prove2.me/theorems/850ff6d4-c991-5c59-8f08-afceaa5107e5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cech D apply f7bba52af8b9: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cech D apply f7bba52af8b9
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cech D apply f7bba52af8b9 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq cech D apply f7bba52af8b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L161-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L161-L181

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9 (n : ℕ) (φ : KH.CechC S ι M n) (I : KH.Cell K ι (n + 1)) :
    KH.cechD S ι M n φ I = ∑ p ∈ Finset.univ.sigma I.1,
      if (∀ l, (rem I.1 p l).Nonempty) ∧ ∑ l, ((rem I.1 p l).card - 1) = n then
        sg I.1 p • KH.cellRes S M (rem I.1 p) I.1 (val S M n φ (rem I.1 p)) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«cechD_apply» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_cechD_apply_f7bba52af8b9
