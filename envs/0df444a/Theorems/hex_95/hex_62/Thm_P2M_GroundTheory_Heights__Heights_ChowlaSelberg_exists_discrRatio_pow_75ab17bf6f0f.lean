-- Prove2me | Theorems.hex_95.hex_62.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:04.169085+00:00
-- url     : https://prove2.me/theorems/9562e128-c625-5fcd-a7e0-ba5401a1cc92
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg exists discr Ratio pow 75ab17bf6f0f: P2 M Ground Theory Heights  Heights Chowla Selberg exists discr Ratio pow 75ab17bf6f0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg exists discr Ratio pow 75ab17bf6f0f construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg exists discr Ratio pow 75ab17bf6f0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L142-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L142-L154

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
variable [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f (hW : WCocycle.Statement S) (hΔ : DeltaRatioIntegral.Statement)
    (hj : JIntegral.Statement S) (L : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (𝔭 : (Ideal (𝓞 K))⁰) (hp : (Ideal.absNorm (𝔭 : Ideal (𝓞 K))).Prime) (n : ℕ) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭 ^ (n + 1)) =
      discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭) * c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«exists_discrRatio_pow» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f
