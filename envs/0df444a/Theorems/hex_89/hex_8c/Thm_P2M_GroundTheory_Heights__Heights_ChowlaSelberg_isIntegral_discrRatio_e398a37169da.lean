-- Prove2me | Theorems.hex_89.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:53.649986+00:00
-- url     : https://prove2.me/theorems/898cf5f5-45ba-5700-be54-b5d2286e3437
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg is Integral discr Ratio e398a37169da: P2 M Ground Theory Heights  Heights Chowla Selberg is Integral discr Ratio e398a37169da
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg is Integral discr Ratio e398a37169da construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg is Integral discr Ratio e398a37169da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L127-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L127-L138

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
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
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da (hΔ : DeltaRatioIntegral.Statement)
    (hj : ∀ L : PeriodPair, latticeEnd L = cmRing σ → IsIntegral ℤ (weierstrassCurve L).j)
    (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔭 : (Ideal (𝓞 K))⁰)
    (hp : (Ideal.absNorm (𝔭 : Ideal (𝓞 K))).Prime) :
    IsIntegral ℤ (discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«isIntegral_discrRatio» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
