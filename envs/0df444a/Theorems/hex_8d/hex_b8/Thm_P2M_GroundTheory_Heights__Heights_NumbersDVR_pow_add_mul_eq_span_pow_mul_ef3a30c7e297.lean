-- Prove2me | Theorems.hex_8d.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pow_add_mul_eq_span_pow_mul_ef3a30c7e297
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_pow_add_mul_eq_span_pow_mul_ef3a30c7e297
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:11:57.985438+00:00
-- url     : https://prove2.me/theorems/8db88eb5-9594-5069-b2d4-5583471cce2c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR pow add mul eq span pow mul ef3a30c7e297: P2 M Ground Theory Heights  Heights Numbers DVR pow add mul eq span pow mul ef3a30c7e297
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR pow add mul eq span pow mul ef3a30c7e297 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR pow add mul eq span pow mul ef3a30c7e297 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpColonFinite.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpColonFinite.lean#L10-L24

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_39.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpColonFinite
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
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_pow_add_mul_eq_span_pow_mul_ef3a30c7e297 {A : Type*} [CommRing A] {I : Ideal A} {k n₀ : ℕ} {y : A}
    (h : I ^ (n₀ + k) = Ideal.span {y} * I ^ n₀) (s : ℕ) :
    I ^ (n₀ + k * s) = Ideal.span {y ^ s} * I ^ n₀ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«pow_add_mul_eq_span_pow_mul» := P2M_GroundTheory_Heights__Heights_NumbersDVR_pow_add_mul_eq_span_pow_mul_ef3a30c7e297
