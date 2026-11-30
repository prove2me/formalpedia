-- Prove2me | Theorems.hex_54.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_coe_monoList_7154a67616a7
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_coe_monoList_7154a67616a7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:49:16.982333+00:00
-- url     : https://prove2.me/theorems/54d5ade4-3297-5580-8b97-1f0871069d10
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent coe mono List 7154a67616a7: P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent coe mono List 71
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent coe mono List 7154a67616a7 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR flag Further Term independent coe mono List 7154a67616a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L171-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinFlagFurtherTermIndep.lean#L171-L185

import Mathlib
import Definitions.hex_5a.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisFurther
import Definitions.hex_50.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreMore
import Definitions.hex_24.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_FullFlag
import Definitions.hex_8a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinPlainPolyPairNum
import Definitions.hex_03.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSymmRelabel
import Definitions.hex_66.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFlagFurtherTermIndep
import Theorems.hex_94.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FlagTypings_coe_monoList_5c30c97751a1
import Theorems.hex_d6.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_rename_divDiff_eq_sum_ea3335a284c6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR.flagFurtherTerm_independent
open plainPairNumber (term rename_divDiff_eq_sum)

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_coe_monoList_7154a67616a7 {r : ℕ} {A : Type*} (deg : Fin r → A) (μ : Fin r →₀ ℕ) :
    ((IndefiniteRowSideFullHecke.NumbersDVR.Bundles.monoList deg μ : List A) : Multiset A) =
      (Finsupp.toMultiset μ).map deg := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«flagFurtherTerm_independent».«coe_monoList» := P2M_GroundTheory_Heights__Heights_NumbersDVR_flagFurtherTerm_independent_coe_monoList_7154a67616a7
