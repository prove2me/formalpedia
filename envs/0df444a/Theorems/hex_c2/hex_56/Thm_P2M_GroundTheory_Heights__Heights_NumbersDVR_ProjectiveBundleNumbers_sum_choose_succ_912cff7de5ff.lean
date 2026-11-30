-- Prove2me | Theorems.hex_c2.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ProjectiveBundleNumbers_sum_choose_succ_912cff7de5ff
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_ProjectiveBundleNumbers_sum_choose_succ_912cff7de5ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:04.406592+00:00
-- url     : https://prove2.me/theorems/c2569970-120b-5661-9040-cc6693a0f0fa
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Projective Bundle Numbers sum choose succ 912cff7de5ff: P2 M Ground Theory Heights  Heights Numbers DVR Projective Bundle Numbers sum choose succ 912cff
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Projective Bundle Numbers sum choose succ 912cff7de5ff construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Projective Bundle Numbers sum choose succ 912cff7de5ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/RingKrullDimQuotComapRename.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/RingKrullDimQuotComapRename.lean#L22-L31

import Mathlib
import Definitions.hex_95.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisor
import Definitions.hex_e4.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagBundle
import Definitions.hex_fd.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsHsymmShift
import Definitions.hex_8b.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsGenericPoint
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_d3.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsFieldIntersectionExample
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_4c.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_RingKrullDimQuotComapRename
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.ProjectiveBundleNumbers

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_ProjectiveBundleNumbers_sum_choose_succ_912cff7de5ff (n : ℕ) (U : ℕ → ℤ) :
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℤ) * U k =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * U k +
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * U (k + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«ProjectiveBundleNumbers».«sum_choose_succ» := P2M_GroundTheory_Heights__Heights_NumbersDVR_ProjectiveBundleNumbers_sum_choose_succ_912cff7de5ff
