-- Prove2me | Theorems.hex_86.hex_de.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_finsum_sub_mul_eq_of_support_efc6f6cb6bb0
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_finsum_sub_mul_eq_of_support_efc6f6cb6bb0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:07.639675+00:00
-- url     : https://prove2.me/theorems/86de5546-2ba1-56c4-9a55-536100aec931
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR finsum sub mul eq of support efc6f6cb6bb0: P2 M Ground Theory Heights  Heights Numbers DVR finsum sub mul eq of support efc6f6cb6bb0
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR finsum sub mul eq of support efc6f6cb6bb0 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR finsum sub mul eq of support efc6f6cb6bb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpDivisorPush.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpDivisorPush.lean#L40-L53

import Mathlib
import Definitions.hex_41.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BlowUpPushHypothesesExample
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_42.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpDivisorPush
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
universe u
open Classical

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_finsum_sub_mul_eq_of_support_efc6f6cb6bb0 {α : Type*} (Z₁ Z₂ n : α → ℤ) (p : α → Prop)
    (h₁ : (Function.support Z₁).Finite) (h₂ : (Function.support Z₂).Finite)
    (hv : ∀ W, Z₁ W - Z₂ W ≠ 0 → p W) :
    ∑ᶠ W, (Z₁ W - Z₂ W) * n W =
      ∑ᶠ W, Z₁ W * (if p W then n W else 0) - ∑ᶠ W, Z₂ W * (if p W then n W else 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«finsum_sub_mul_eq_of_support» := P2M_GroundTheory_Heights__Heights_NumbersDVR_finsum_sub_mul_eq_of_support_efc6f6cb6bb0
