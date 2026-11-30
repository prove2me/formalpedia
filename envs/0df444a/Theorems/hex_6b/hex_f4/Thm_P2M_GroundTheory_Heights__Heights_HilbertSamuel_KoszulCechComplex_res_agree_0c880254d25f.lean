-- Prove2me | Theorems.hex_6b.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_res_agree_0c880254d25f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_res_agree_0c880254d25f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:05:42.61447+00:00
-- url     : https://prove2.me/theorems/6bf4f1a0-4d5b-4293-8ae9-ee7bc22242b0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex res agree 0c880254d25f: P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex res agree 0c880254d25f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex res agree 0c880254d25f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Koszul Cech Complex res agree 0c880254d25f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L136-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKoszulCechComplex.lean#L136-L198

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_res_agree_0c880254d25f {M : Type*} [AddCommGroup M] [Module (MRingOver S ι) M] {z : KH.CechC S ι M 0}
    (hz : KH.cechD S ι M 0 z = 0) (I : ∀ k, Finset (ι k)) (A B : KH.Cell K ι 0) (hA : ∀ l, A.1 l ⊆ I l)
    (hB : ∀ l, B.1 l ⊆ I l) (k₀ : K) (hAB : ∀ l, l ≠ k₀ → A.1 l = B.1 l) :
    KH.cellRes S M A.1 I (z A) = KH.cellRes S M B.1 I (z B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«KoszulCechComplex».«res_agree» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechComplex_res_agree_0c880254d25f
