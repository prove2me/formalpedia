-- Prove2me | Theorems.hex_98.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:00.688497+00:00
-- url     : https://prove2.me/theorems/98eaca12-e631-488a-bf8a-b783492cfe7e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DSq val cech D cc3775908b17: P2 M Ground Theory Heights  Heights Kleiman KHCech DSq val cech D cc3775908b17
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DSq val cech D cc3775908b17 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DSq val cech D cc3775908b17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDSq.lean#L183-L188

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17 (n : ℕ) (φ : KH.CechC S ι M n) (X : ∀ k, Finset (ι k))
    (hX : (∀ l, (X l).Nonempty) ∧ ∑ l, ((X l).card - 1) = n + 1) :
    val S M (n + 1) (KH.cechD S ι M n φ) X = ∑ p ∈ Finset.univ.sigma X,
      if (∀ l, (rem X p l).Nonempty) ∧ ∑ l, ((rem X p l).card - 1) = n then
        sg X p • KH.cellRes S M (rem X p) X (val S M n φ (rem X p)) else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDSq».«val_cechD» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_val_cechD_cc3775908b17
