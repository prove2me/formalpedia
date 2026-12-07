-- Prove2me | Theorems.hex_c0.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_sum_log_norm_discrRatio_e0b73f8b01b0
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_sum_log_norm_discrRatio_e0b73f8b01b0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:09:55.922792+00:00
-- url     : https://prove2.me/theorems/c01f0b3d-605b-5fce-bf63-86c1658e10df
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg sum log norm discr Ratio e0b73f8b01b0: P2 M Ground Theory Heights  Heights Chowla Selberg sum log norm discr Ratio e0b73f8b01b0
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg sum log norm discr Ratio e0b73f8b01b0 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg sum log norm discr Ratio e0b73f8b01b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L86-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PMeanOverEmbeddings.lean#L86-L169

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_da.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_StatementsMean
import Definitions.hex_9b.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PPeriodLatticeCM
import Definitions.hex_51.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PMeanOverEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace GroundTheory.Global GroundTheory.Global.Elliptic Module
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_sum_log_norm_discrRatio_e0b73f8b01b0 {S : PrimeDiscriminant K} {F : CMFamily K}
    (hConj : WConjugate.Statement S F) (hIdeal : WIdeal.Statement S)
    (hCM : PeriodLatticeCM.Statement S F) (𝔞 : (Ideal (𝓞 K))⁰) :
    (∑ s : F.k →+* ℂ, Real.log ‖discrRatio (F.restrict s) (F.periodLattice s)
        (FractionalIdeal.mk0 K 𝔞)‖) =
      6 * finrank ℚ F.k * Real.log (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ∧
    ∀ s : F.k →+* ℂ, discrRatio (F.restrict s) (F.periodLattice s) (FractionalIdeal.mk0 K 𝔞) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«sum_log_norm_discrRatio» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_sum_log_norm_discrRatio_e0b73f8b01b0
