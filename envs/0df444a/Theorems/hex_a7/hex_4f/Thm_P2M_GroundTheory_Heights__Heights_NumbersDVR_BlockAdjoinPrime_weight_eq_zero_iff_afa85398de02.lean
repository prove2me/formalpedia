-- Prove2me | Theorems.hex_a7.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_weight_eq_zero_iff_afa85398de02
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_weight_eq_zero_iff_afa85398de02
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:05:22.338724+00:00
-- url     : https://prove2.me/theorems/a74fccfa-ca0b-4812-a663-c478a01a6583
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Block Adjoin Prime weight eq zero iff afa85398de02: P2 M Ground Theory Heights  Heights Numbers DVR Block Adjoin Prime weight eq zero iff afa85398de02
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Block Adjoin Prime weight eq zero iff afa85398de02 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Block Adjoin Prime weight eq zero iff afa85398de02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlockAdjoinPrime.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlockAdjoinPrime.lean#L83-L100

import Mathlib
import Definitions.hex_2f.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsCN
import Definitions.hex_a8.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlockAdjoinPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.BlockAdjoinPrime
variable {R : Type*} [CommRing R] {K : Type*} {ι : K → Type*}
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_weight_eq_zero_iff_afa85398de02 (d : (Σ k, ι k) →₀ ℕ) (B : Set K) :
    (∀ k ∈ B, Finsupp.weight (blockWeight ι) d k = 0) ↔ ∀ v ∈ d.support, v.1 ∉ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlockAdjoinPrime».«weight_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_weight_eq_zero_iff_afa85398de02
