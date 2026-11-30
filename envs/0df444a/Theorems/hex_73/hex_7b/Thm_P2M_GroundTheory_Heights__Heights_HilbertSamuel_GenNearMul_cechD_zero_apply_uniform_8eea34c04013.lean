-- Prove2me | Theorems.hex_73.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cechD_zero_apply_uniform_8eea34c04013
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cechD_zero_apply_uniform_8eea34c04013
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:58:28.637777+00:00
-- url     : https://prove2.me/theorems/737be1d5-ab61-5c9e-8db5-eec6974c717d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cech D zero apply uniform 8eea34c04013: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cech D zero apply uniform 8eea34
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cech D zero apply uniform 8eea34c04013 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen Near Mul cech D zero apply uniform 8eea34c04013 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L160-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenNearMul.lean#L160-L227

import Mathlib
import Definitions.hex_67.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearMul
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_c5.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearMul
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenNearMul
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
  {M : Type} [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
  {W : Ideal (MRingOver S ι)}
variable (T : Submonoid (MRingOver S ι))
variable {T}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cechD_zero_apply_uniform_8eea34c04013 (I : KH.Cell K ι 1) :
    ∃ J₁ J₂ : KH.Cell K ι 0, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (N : Type) [AddCommGroup N] [Module (MRingOver S ι) N] (f : KH.CechC S ι N 0),
        KH.cechD S ι N 0 f I = σ • (KH.cellRes S N J₁.1 I.1 (f J₁) - KH.cellRes S N J₂.1 I.1 (f J₂)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenNearMul».«cechD_zero_apply_uniform» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearMul_cechD_zero_apply_uniform_8eea34c04013
