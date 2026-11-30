-- Prove2me | Theorems.hex_c9.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:17:40.513343+00:00
-- url     : https://prove2.me/theorems/c97b5771-2822-5732-adf8-13d5e436c10b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D zero apply 31505a48f917: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D zero apply 31505a48
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D zero apply 31505a48f917 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Twist Generated cech D zero apply 31505a48f917 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L126-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenTwistGenerated.lean#L126-L200

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917 {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] (I : KH.Cell K ι 1) :
    ∃ J₁ J₂ : KH.Cell K ι 0, (∀ k, J₁.1 k ⊆ I.1 k) ∧ (∀ k, J₂.1 k ⊆ I.1 k) ∧ ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ f : KH.CechC S ι M 0, KH.cechD S ι M 0 f I =
        σ • (KH.cellRes S M J₁.1 I.1 (f J₁) - KH.cellRes S M J₂.1 I.1 (f J₂)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenTwistGenerated».«cechD_zero_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_zero_apply_31505a48f917
