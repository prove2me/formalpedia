-- Prove2me | Theorems.hex_88.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:28.079136+00:00
-- url     : https://prove2.me/theorems/88817ce7-785b-5c99-8ec3-5532383e51c1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cech D pair 3a8949ed3bc7: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cech D pair 3a8949ed3bc7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cech D pair 3a8949ed3bc7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex cech D pair 3a8949ed3bc7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L57-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L57-L134

import Mathlib
import Definitions.hex_f3.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCech
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_04.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechComplex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.KoszulCechComplex
set_option linter.unusedSectionVars false
open KoszulCech GenTwistGenerated
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7 {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] (E : KH.Cell K ι 1) (k₀ : K)
    (a b : ι k₀) (hab : a ≠ b) (hE : E.1 k₀ = {a, b}) (A B : KH.Cell K ι 0)
    (hA : A.1 = Function.update E.1 k₀ {a}) (hB : B.1 = Function.update E.1 k₀ {b}) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ f : KH.CechC S ι M 0,
      KH.cechD S ι M 0 f E = σ • (KH.cellRes S M A.1 E.1 (f A) - KH.cellRes S M B.1 E.1 (f B)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«cechD_pair» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_cechD_pair_3a8949ed3bc7
