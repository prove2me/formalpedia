-- Prove2me | Theorems.hex_a7.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_mem_ratios_a6d4727fe049
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_mem_ratios_a6d4727fe049
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:44.77235+00:00
-- url     : https://prove2.me/theorems/a712c151-c293-4018-b751-ccd9b28cbd7c
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt mem ratios a6d4727fe049: P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt mem ratios a6d4727fe049
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt mem ratios a6d4727fe049 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Pair Number Relabel Alt mem ratios a6d4727fe049 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinPairNumRelabel.lean#L25-L34

import Mathlib
import Definitions.hex_4f.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_JoinCoordCompMidSwapVars
import Definitions.hex_5c.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsVerticalComponentFibre
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_00.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosurePullback
import Definitions.hex_aa.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPointNumbers
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_41.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPairNumRelabel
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
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IFamily IsFieldIntersection)
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabelAlt

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_mem_ratios_a6d4727fe049 {Ω₁ : Type*} [Field Ω₁] {K₀ : Type} {κ : K₀ → Type} (y : (Σ k, κ k) → Ω₁) (z : Ω₁) :
    z ∈ Set.range (fun q : (Σ k, κ k × κ k) => y ⟨q.1, q.2.1⟩ / y ⟨q.1, q.2.2⟩) ↔
      ∃ a b : Σ k, κ k, a.1 = b.1 ∧ y a / y b = z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PairNumberRelabelAlt».«mem_ratios» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabelAlt_mem_ratios_a6d4727fe049
