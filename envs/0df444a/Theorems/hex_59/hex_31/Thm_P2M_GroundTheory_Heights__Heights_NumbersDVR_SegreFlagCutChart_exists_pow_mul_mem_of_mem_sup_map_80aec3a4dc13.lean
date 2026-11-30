-- Prove2me | Theorems.hex_59.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChart_exists_pow_mul_mem_of_mem_sup_map_80aec3a4dc13
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChart_exists_pow_mul_mem_of_mem_sup_map_80aec3a4dc13
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:17:51.590135+00:00
-- url     : https://prove2.me/theorems/59318bc1-9725-5fce-8d41-7b8a5b633bfc
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart exists pow mul mem of mem sup map 80aec3a4dc13: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart exists pow mul
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart exists pow mul mem of mem sup map 80aec3a4dc13 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart exists pow mul mem of mem sup map 80aec3a4dc13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChart.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChart.lean#L14-L34

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_5d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChart

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChart_exists_pow_mul_mem_of_mem_sup_map_80aec3a4dc13 {R S F : Type*} [CommRing R] [CommRing S] [FunLike F S R]
    [RingHomClass F S R] (f : F) (A I : Ideal R) (J : Ideal S) (v : R) (hI : I ≤ A)
    (hJ : ∀ q ∈ J, ∃ n : ℕ, v ^ n * f q ∈ A) : ∀ x ∈ I ⊔ J.map f, ∃ n : ℕ, v ^ n * x ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChart».«exists_pow_mul_mem_of_mem_sup_map» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChart_exists_pow_mul_mem_of_mem_sup_map_80aec3a4dc13
