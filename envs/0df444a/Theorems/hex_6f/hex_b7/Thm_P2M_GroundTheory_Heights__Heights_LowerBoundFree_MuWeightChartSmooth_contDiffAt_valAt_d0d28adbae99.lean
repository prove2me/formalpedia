-- Prove2me | Theorems.hex_6f.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:50:57.825433+00:00
-- url     : https://prove2.me/theorems/6fb7c7bc-c1f1-54d3-823d-648bd0f4d65c
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At val At d0d28adbae99: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At v
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At val At d0d28adbae99 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Weight Chart Smooth cont Diff At val At d0d28adbae99 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L60-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ContDiffAtSqrtQuotNormSq.lean#L60-L81

import Mathlib
import Definitions.hex_42.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuWeightChartSmooth
import Definitions.hex_a7.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuLineNormEq
import Definitions.hex_25.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMuFrameExists
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuWeightChartSmooth
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {K : Type} [Fintype K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)]
  [∀ τ, Module Ω (E τ)]
omit [Algebra ℚ Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99 {y : (Σ k, ι k) → Ω} {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ}
    {t : Fin m → ℂ} (hγ : ∀ p, ContDiffAt ℝ 2 (fun t' => γ t' p) t)
    (hP : ∀ᶠ t' in 𝓝 t, γ t' ∈ mcPts (mCoordIdeal y)) {a : Ω} {v : ℂ}
    (hv : IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y a (γ t) v) :
    ContDiffAt ℝ 2 (fun t' => valAt y a (γ t')) t ∧ valAt y a (γ t) = v ∧
      ∀ᶠ t' in 𝓝 t, IsValueAt y a (γ t') (valAt y a (γ t')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuWeightChartSmooth».«contDiffAt_valAt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuWeightChartSmooth_contDiffAt_valAt_d0d28adbae99
