-- Prove2me | Theorems.hex_a4.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_closed_32a3f8073e38
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_closed_32a3f8073e38
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:12:53.160226+00:00
-- url     : https://prove2.me/theorems/a4ab6b70-8e88-598e-972e-0c28131673a4
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral closed 32a3f8073e38: P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral closed 32a3f8073e38
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral closed 32a3f8073e38 construction uses the P2 M Ground Theory Heights  Heights Nine Statements w Unfolding Integral closed 32a3f8073e38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L223-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PWeightedUnfoldingIntegral.lean#L223-L235

import Mathlib
import Definitions.hex_f0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_WeightedUnfoldingIntegral
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_f1.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_MeasureInterEqOfIsFundamentalDomain
import Definitions.hex_b3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PWeightedUnfoldingIntegral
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder
universe u
open GroundTheory.Heights₂.Heights.FiniteCovolume
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_closed_32a3f8073e38 {W : Type u} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (h : HermitianForm F E W) (v : Basis ι E W)
    (M : Majorant h v) (c : InfinitePlace E → ℝ) (hc : ∀ w, 0 < c w)
    (μ : Measure (archUnitary h v)) [μ.IsHaarMeasure]
    (D : ℕ) (La : AddSubgroup W) (x₀ : W) (hLa : IsDIntegral h D La) (hx₀ : x₀ ∈ La) (hne : x₀ ≠ 0)
    (hiso : h.toSesq x₀ x₀ = 0) (FD : Set (archUnitary h v))
    (hFD : IsFundamentalDomain (vecStabGroup h v La x₀) FD μ) :
    μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < 1}) < ⊤ ∧
      ∀ t : ℝ, 0 < t → μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < t}) =
        ENNReal.ofReal t ^ (2 * finrank ℚ F * (finrank E W - 1)) *
          μ (FD ∩ {g | wlen M c (invApply g (vecAt v x₀)) < 1}) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«wUnfoldingIntegral_closed» := P2M_GroundTheory_Heights__Heights_NineStatements_wUnfoldingIntegral_closed_32a3f8073e38
